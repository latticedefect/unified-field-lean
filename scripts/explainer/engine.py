"""The 2D engine of the explainer video: beats with a voice, and frames that build the maths up in step with it.

A scene is a list of beats (one narration sentence each) and a function draw(fig, t, B) that draws the frame at time t,
using B to ask how far each beat has got (B.a(i): fade-in of beat i, B.p(i, d): progress over d seconds, B.on(i): has
started). Narration is macOS `say`; frames are matplotlib (Sage's Python); ffmpeg joins them.

Run with Sage's Python:  /usr/local/bin/sage -python scripts/explainer/video2d.py <workdir> <scene numbers…>
"""
import functools, hashlib, json, os, subprocess, textwrap
from multiprocessing import get_context

FPS, W, H = int(os.environ.get('EXPLAINER_FPS', 30)), 1280, 720
DPI = int(os.environ.get('EXPLAINER_DPI', 150))    # figure is 12.8 x 7.2 in: 150 gives 1920 x 1080, 100 gives 1280 x 720
# 'siri': the Mac's own system voice, which `say` uses when no voice is named. It must be set to Siri (System Settings, Accessibility, Spoken Content,
# System Voice); Siri voices are in no list and have no name for `say -v`. Any other value is a name from `say -v '?'`, for instance Samantha.
VOICE = os.environ.get('EXPLAINER_VOICE', 'siri')
RATE, GAIN = (190, 4.0) if VOICE == 'siri' else (165, 0.0)      # words a minute, and decibels: Siri is slower and quieter
GAP, TAIL = 0.45, 1.0          # silence after each beat, and at the end of a scene
FADE = 0.4                     # every section fades in from and out to the background over this many seconds
CAPTIONS = True                # burned-in captions (the 2D cut); the animated cut uses a subtitle track instead

BG, INK, DIM, GOLD, BLUE, RED, GREEN = '#0b0e16', '#ece6d6', '#8a90a2', '#e8b04a', '#6aa7e8', '#e06a5a', '#7cc79a'


class Beats:
    """Times of the beats of one scene, and how far each has got at time t."""

    def __init__(self, starts, ends, t):
        self.starts, self.ends, self.t = starts, ends, t

    def s(self, i):
        return self.starts[i]

    def on(self, i):
        return self.t >= self.starts[i]

    def u(self, i):
        return max(0.0, self.t - self.starts[i])

    def p(self, i, d=1.0):
        """Progress of beat i over d seconds, smoothed, in [0, 1]."""
        x = min(1.0, self.u(i) / d) if self.on(i) else 0.0
        return x * x * (3 - 2 * x)

    def a(self, i, d=0.5):
        return self.p(i, d)

    def span(self, i):
        """Progress across the whole of beat i, in [0, 1]."""
        L = self.ends[i] - self.starts[i]
        return self.p(i, L)

    def e(self, i):
        """The time beat i ends."""
        return self.ends[i]

    def q(self, i, start=0.0, d=1.0):
        """Progress over d seconds of something that starts `start` seconds after beat i starts (start < 0: before it)."""
        x = (self.t - self.starts[i] - start) / d
        x = min(1.0, max(0.0, x))
        return x * x * (3 - 2 * x)

    def win(self, i, j=None, d=0.6):
        """Visible from the start of beat i to the end of beat j (default i): fades in and out over d seconds."""
        j = i if j is None else j
        x = min(1.0, max(0.0, (self.t - self.starts[i]) / d), 1.0) if self.t >= self.starts[i] else 0.0
        y = 1.0 if j == len(self.ends) - 1 else min(1.0, max(0.0, (self.ends[j] - self.t) / d))
        v = min(x, y)
        return v * v * (3 - 2 * v)

    def current(self):
        k = 0
        for i, s in enumerate(self.starts):
            if self.t >= s:
                k = i
        return k


def dur(path):
    r = subprocess.run(['ffprobe', '-v', 'error', '-show_entries', 'format=duration', '-of', 'json', path],
                       capture_output=True, text=True, check=True)
    return float(json.loads(r.stdout)['format']['duration'])


def beat(b):
    """A beat is a sentence, or (sentence, silent seconds after it), or (sentence, silent seconds, what the voice says instead)."""
    if isinstance(b, str):
        return b, 0.0, b
    return b[0], float(b[1]) if len(b) > 1 else 0.0, b[2] if len(b) > 2 else b[0]


def _clip(work, said):
    return f'{work}/voice/' + hashlib.sha1(f'{VOICE}|{RATE}|{said}'.encode()).hexdigest()[:16] + '.wav'


def align(path, said):
    """Where the words fall: knots (place in the text, seconds), found by matching the text's stops with the pauses in the recording. Between two
    knots the letters run evenly. Kept beside the clip as json."""
    import wave
    import numpy as np
    with wave.open(path) as w:
        fs = w.getframerate()
        x = np.abs(np.frombuffer(w.readframes(w.getnframes()), '<i2').astype(float))
    n = fs // 100
    e = x[:len(x) // n * n].reshape(-1, n).mean(1)
    loud = e > 0.012 * np.percentile(e, 95) + 4
    on = np.nonzero(loud)[0]
    t0, t1 = on[0] / 100, (on[-1] + 1) / 100
    gaps, k = [], on[0]
    while k < on[-1]:                                             # pauses of at least 0.08 s
        if loud[k]:
            k += 1
            continue
        j = k
        while not loud[j]:
            j += 1
        if j - k >= 8:
            gaps.append((k / 100, j / 100))
        k = j
    stops = [(k + 1, k + 2, 1.0 if c in '.?!' else 0.6 if c in ':;' else 0.3) for k, c in enumerate(said[:-2]) if c in '.?!:;,' and said[k + 1] == ' ']
    rate = (t1 - t0 - sum(b - a for a, b in gaps if b - a > 0.15)) / max(1, len(said))         # seconds a letter
    S = [(0, 0, 0.0)] + stops + [(len(said), len(said), 0.0)]
    P = [(t0, t0)] + gaps + [(t1, t1)]
    N, M = len(S), len(P)
    skip_s = lambda a, b: sum(1.2 * S[i][2] ** 2 for i in range(a + 1, b))
    skip_p = lambda a, b: sum(min(1.0, 2.0 * max(0.0, P[j][1] - P[j][0] - 0.10)) for j in range(a + 1, b))
    best, back = {(0, 0): 0.0}, {}
    for i in range(1, N):
        for j in range(1, M):
            if (i == N - 1) != (j == M - 1):
                continue
            c = None
            for a in range(max(0, i - 6), i):
                for b in range(max(0, j - 9), j):
                    if (a, b) not in best:
                        continue
                    inside = sum(P[q][1] - P[q][0] for q in range(b + 1, j) if P[q][1] - P[q][0] > 0.15)
                    drift = abs(P[j][0] - P[b][1] - inside - rate * (S[i][0] - S[a][1]))
                    want = 0.12 + 0.35 * S[i][2]
                    fit = 0.0 if i == N - 1 else 0.6 * abs(P[j][1] - P[j][0] - want)
                    v = best[a, b] + 1.1 * drift + fit + skip_s(a, i) + skip_p(b, j)
                    if c is None or v < c[0]:
                        c = (v, a, b)
            if c:
                best[i, j], back[i, j] = c[0], c[1:]
    knots, at = [], (N - 1, M - 1)
    if at not in best:
        return [(0, t0), (len(said), t1)]
    while at != (0, 0):
        i, j = at
        knots += [(S[i][1], P[j][1]), (S[i][0], P[j][0])] if i < N - 1 else [(len(said), t1)]
        at = back[at]
    return [(0, t0)] + knots[::-1]


@functools.lru_cache(maxsize=None)
def _knots(work, said):
    try:
        with open(_clip(work, said)[:-4] + '.json') as fh:
            return tuple(map(tuple, json.load(fh)))
    except OSError:
        return None


def cue(B, beats, i, frag):
    """The moment (seconds) the voice says `frag` in beat i. `beats` is the section's BEATS."""
    _, pause, said = beat(beats[i])
    at = said.index(frag)
    K = _knots(os.environ.get('EXPLAINER_WORK', ''), said)
    if not K:
        return B.s(i) + (B.e(i) - B.s(i) - GAP - pause) * at / len(said)
    for (a, ta), (b, tb) in zip(K, K[1:]):
        if a <= at < b:
            return B.s(i) + ta + (tb - ta) * (at - a) / (b - a)
    return B.s(i) + K[-1][1]


def voice(beats, work, tag):
    """One audio file per beat, cached by its words; returns (starts, ends, total, wavs)."""
    starts, ends, wavs, t = [], [], [], 0.6
    os.makedirs(f'{work}/voice', exist_ok=True)
    for i, b in enumerate(beats):
        text, pause, said = beat(b)
        a = _clip(work, said)
        if not os.path.exists(a):
            tmp = f'{a[:-4]}.{os.getpid()}.wav'
            named = [] if VOICE == 'siri' else ['-v', VOICE]
            subprocess.run(['say'] + named + ['-r', str(RATE), '--data-format=LEI16@48000', '-o', tmp, said], check=True)
            os.replace(tmp, a)
        if not os.path.exists(a[:-4] + '.json'):
            tmp = f'{a[:-4]}.{os.getpid()}.json'
            with open(tmp, 'w') as fh:
                json.dump(align(a, said), fh)
            os.replace(tmp, a[:-4] + '.json')
        d = dur(a) + pause
        starts.append(t)
        ends.append(t + d + GAP)
        wavs.append((a, t))
        t += d + GAP
    return starts, ends, t + TAIL, wavs


def fade(fig, t, total):
    """The section's fade in and out."""
    import matplotlib.patches as mp
    a = max(0.0, 1 - t / FADE, 1 - (total - 1.5 / FPS - t) / FADE)
    if a > 0:
        fig.add_artist(mp.Rectangle((0, 0), 1, 1, transform=fig.transFigure, color=fig.get_facecolor(), alpha=min(1.0, a), zorder=1e6))


def mix(wavs, total, out):
    """Place each beat's audio at its start time in one track of the scene's length."""
    inputs, filt = [], []
    for k, (a, t0) in enumerate(wavs):
        inputs += ['-i', a]
        ms = int(round(t0 * 1000))
        filt.append(f'[{k}:a]aresample=48000,aformat=channel_layouts=stereo,volume={GAIN}dB,adelay={ms}|{ms}[a{k}]')
    filt.append(''.join(f'[a{k}]' for k in range(len(wavs))) + f'amix=inputs={len(wavs)}:normalize=0,alimiter=limit=0.80:level=false,apad,atrim=0:{total:.3f}[out]')
    subprocess.run(['ffmpeg', '-y', '-v', 'error'] + inputs + ['-filter_complex', ';'.join(filt), '-map', '[out]', '-ar', '48000', out],
                   check=True)


def _render_chunk(args):
    modname, scene_name, frames, starts, ends, beats, outdir, captions, total = args
    import importlib
    import matplotlib
    matplotlib.use('Agg')
    import matplotlib.pyplot as plt
    setup_style(matplotlib)
    mod = importlib.import_module(modname)
    draw = getattr(mod, scene_name)
    fig = plt.figure(figsize=(W / 100, H / 100), dpi=DPI)
    for f in frames:
        if os.path.exists(f'{outdir}/f_{f:05d}.png'):
            continue
        t = f / FPS
        fig.clf()
        fig.patch.set_facecolor(getattr(mod, 'BG', BG))
        B = Beats(starts, ends, t)
        draw(fig, t, B)
        if captions:
            caption(fig, beat(beats[B.current()])[0], B)
        fade(fig, t, total)
        fig.savefig(f'{outdir}/f_{f:05d}.tmp.png', dpi=DPI, facecolor=fig.get_facecolor(), pil_kwargs={'compress_level': 1})
        os.replace(f'{outdir}/f_{f:05d}.tmp.png', f'{outdir}/f_{f:05d}.png')
    plt.close(fig)
    return len(frames)


def setup_style(matplotlib):
    matplotlib.rcParams.update({
        'mathtext.fontset': 'stix', 'font.family': 'STIXGeneral', 'font.size': 15,
        'text.color': INK, 'axes.edgecolor': DIM, 'axes.labelcolor': INK, 'xtick.color': DIM, 'ytick.color': DIM,
        'axes.facecolor': BG, 'figure.facecolor': BG, 'savefig.facecolor': BG,
    })


def caption(fig, text, B):
    """The sentence being spoken, small, at the bottom."""
    lines = textwrap.wrap(text, 140)
    fig.text(0.5, 0.028 + 0.026 * (len(lines) - 1), '\n'.join(lines), ha='center', va='bottom', fontsize=12.5, color=DIM,
             linespacing=1.25)


def lean(fig, names, alpha=1.0):
    """The Lean names behind what is on screen, bottom right."""
    if names:
        fig.text(0.985, 0.935, 'Lean: ' + ', '.join(names), ha='right', va='center', fontsize=11, color=GOLD,
                 alpha=0.85 * alpha, family='DejaVu Sans Mono')


def srt(beats, starts, ends, path):
    """A subtitle track: one cue per beat."""
    ts = lambda s: f'{int(s // 3600):02d}:{int(s % 3600 // 60):02d}:{int(s % 60):02d},{int(round((s % 1) * 1000)) % 1000:03d}'
    with open(path, 'w') as fh:
        for k, (b, s0, s1) in enumerate(zip(beats, starts, ends), 1):
            text, pause, _ = beat(b)
            fh.write(f'{k}\n{ts(s0)} --> {ts(max(s0 + 0.5, s1 - GAP - pause + 0.2))}\n{text}\n\n')


def render_scene(modname, scene_name, beats, work, workers=None, captions=None, tag=None):
    """Voice, frames and audio of one scene; returns the path of its mp4. The scene's files are named by `tag` (default scene_name)."""
    captions = CAPTIONS if captions is None else captions
    workers = workers or int(os.environ.get('EXPLAINER_WORKERS', 8))
    tag = tag or scene_name
    d = f'{work}/{tag}'
    os.makedirs(d, exist_ok=True)
    starts, ends, total, wavs = voice(beats, work, tag)
    n = int(round(total * FPS))
    frames = list(range(n))
    chunks = [frames[k::workers] for k in range(workers)]
    with get_context('spawn').Pool(workers) as pool:
        done = sum(pool.map(_render_chunk, [(modname, scene_name, c, starts, ends, beats, d, captions, total) for c in chunks]))
    mix(wavs, total, f'{d}/audio.wav')
    out = f'{work}/{tag}.mp4'
    srt(beats, starts, ends, f'{d}/subs.srt')
    tmp = f'{d}/av.mp4'
    subprocess.run(['ffmpeg', '-y', '-v', 'error', '-nostdin', '-framerate', str(FPS), '-start_number', '0', '-i', f'{d}/f_%05d.png',
                    '-i', f'{d}/audio.wav', '-c:v', 'libx264', '-pix_fmt', 'yuv420p', '-crf', '20', '-preset', 'medium', '-c:a', 'aac',
                    '-b:a', '160k', '-shortest', tmp], check=True)
    subprocess.run(['ffmpeg', '-y', '-v', 'error', '-nostdin', '-i', tmp, '-i', f'{d}/subs.srt', '-map', '0', '-map', '1',
                    '-c', 'copy', '-c:s', 'mov_text', '-metadata:s:s:0', 'language=eng', out], check=True)
    if not os.environ.get('EXPLAINER_KEEP'):               # a minute of frames is over a gigabyte
        for f in frames:
            os.remove(f'{d}/f_{f:05d}.png')
    print(f'{tag}: {done} frames, {total:.1f} s -> {out}', flush=True)
    return out, starts


# one channel, as the average of two (a plain `-ac 1` adds them in floating point: 3 dB too loud, and it clips), by Apple's encoder, which overshoots least
MONO = ['-af', 'pan=mono|c0=0.5*c0+0.5*c1,alimiter=limit=0.84:level=false', '-c:a', 'aac_at']


def join(paths, out, titles=None, max_mb=None):
    """Join the sections; `titles` become the video's chapters. With `max_mb` the video is encoded again, in two passes, to fit under
    that size (GitHub takes no file over 100 MB), with the voice in mono."""
    lst = out + '.txt'
    with open(lst, 'w') as fh:
        for p in paths:
            fh.write(f"file '{p}'\n")
    meta, t = out + '.ffmeta', 0.0
    with open(meta, 'w') as fh:
        fh.write(';FFMETADATA1\n')
        for p, name in zip(paths, titles or []):
            d = dur(p)
            fh.write(f'[CHAPTER]\nTIMEBASE=1/1000\nSTART={int(t * 1000)}\nEND={int((t + d) * 1000)}\ntitle={name}\n')
            t += d
    base = ['ffmpeg', '-y', '-v', 'error', '-nostdin', '-f', 'concat', '-safe', '0', '-i', lst]
    streams = ['-i', meta, '-map', '0:v', '-map', '0:a', '-map', '0:s?', '-map_metadata', '1', '-map_chapters', '1', '-c:s', 'mov_text',
               '-metadata:s:s:0', 'language=eng', '-movie_timescale', '1000', '-movflags', '+faststart']      # the timescale: chapters need it
    if max_mb is None or sum(os.path.getsize(p) for p in paths) < max_mb * 1e6:
        subprocess.run(base + streams + ['-c:v', 'copy', '-c:a', 'copy', out], check=True)
        return
    total, audio = sum(dur(p) for p in paths), 64
    rate = f'{int(0.97 * max_mb * 8000 / total - audio)}k'
    x264 = ['-c:v', 'libx264', '-preset', 'slow', '-tune', 'animation', '-aq-mode', '3', '-b:v', rate, '-pix_fmt', 'yuv420p', '-passlogfile', out + '.log']
    subprocess.run(base + ['-map', '0:v'] + x264 + ['-pass', '1', '-an', '-sn', '-f', 'null', os.devnull], check=True)
    subprocess.run(base + streams + x264 + ['-pass', '2'] + MONO + ['-b:a', f'{audio}k', out], check=True)
