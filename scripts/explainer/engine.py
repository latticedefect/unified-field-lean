"""The 2D engine of the explainer video: beats with a voice, and frames that build the maths up in step with it.

A scene is a list of beats (one narration sentence each) and a function draw(fig, t, B) that draws the frame at time t,
using B to ask how far each beat has got (B.a(i): fade-in of beat i, B.p(i, d): progress over d seconds, B.on(i): has
started). Narration is macOS `say`; frames are matplotlib (Sage's Python); ffmpeg joins them.

Run with Sage's Python:  /usr/local/bin/sage -python scripts/explainer/video2d.py <workdir> <scene numbers…>
"""
import json, os, subprocess, textwrap
from multiprocessing import get_context

FPS, W, H = 24, 1280, 720
VOICE, RATE = 'Samantha', 165
GAP, TAIL = 0.45, 1.0          # silence after each beat, and at the end of a scene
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


def voice(beats, work, tag):
    """One audio file per beat; returns (starts, ends, total, wavs)."""
    starts, ends, wavs, t = [], [], [], 0.6
    for i, text in enumerate(beats):
        a = f'{work}/{tag}_{i:02d}.aiff'
        if not os.path.exists(a):
            subprocess.run(['say', '-v', VOICE, '-r', str(RATE), '-o', a, text], check=True)
        d = dur(a)
        starts.append(t)
        ends.append(t + d + GAP)
        wavs.append((a, t))
        t += d + GAP
    return starts, ends, t + TAIL, wavs


def mix(wavs, total, out):
    """Place each beat's audio at its start time in one track of the scene's length."""
    inputs, filt = [], []
    for k, (a, t0) in enumerate(wavs):
        inputs += ['-i', a]
        ms = int(round(t0 * 1000))
        filt.append(f'[{k}:a]aresample=48000,aformat=channel_layouts=stereo,adelay={ms}|{ms}[a{k}]')
    filt.append(''.join(f'[a{k}]' for k in range(len(wavs))) + f'amix=inputs={len(wavs)}:normalize=0,apad,atrim=0:{total:.3f}[out]')
    subprocess.run(['ffmpeg', '-y', '-v', 'error'] + inputs + ['-filter_complex', ';'.join(filt), '-map', '[out]', '-ar', '48000', out],
                   check=True)


def _render_chunk(args):
    modname, scene_name, frames, starts, ends, beats, outdir, captions = args
    import importlib
    import matplotlib
    matplotlib.use('Agg')
    import matplotlib.pyplot as plt
    setup_style(matplotlib)
    mod = importlib.import_module(modname)
    draw = getattr(mod, scene_name)
    fig = plt.figure(figsize=(W / 100, H / 100), dpi=100)
    for f in frames:
        t = f / FPS
        fig.clf()
        fig.patch.set_facecolor(BG)
        B = Beats(starts, ends, t)
        draw(fig, t, B)
        if captions:
            caption(fig, beats[B.current()], B)
        fig.savefig(f'{outdir}/f_{f:05d}.png', dpi=100, facecolor=fig.get_facecolor())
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
            fh.write(f'{k}\n{ts(s0)} --> {ts(max(s0 + 0.5, s1 - GAP + 0.2))}\n{b}\n\n')


def render_scene(modname, scene_name, beats, work, workers=4, captions=None):
    """Voice, frames and audio of one scene; returns the path of its mp4."""
    captions = CAPTIONS if captions is None else captions
    d = f'{work}/{scene_name}'
    os.makedirs(d, exist_ok=True)
    starts, ends, total, wavs = voice(beats, work, scene_name)
    n = int(round(total * FPS))
    frames = list(range(n))
    chunks = [frames[k::workers] for k in range(workers)]
    with get_context('spawn').Pool(workers) as pool:
        done = sum(pool.map(_render_chunk, [(modname, scene_name, c, starts, ends, beats, d, captions) for c in chunks]))
    mix(wavs, total, f'{d}/audio.wav')
    out = f'{work}/{scene_name}.mp4'
    srt(beats, starts, ends, f'{d}/subs.srt')
    tmp = f'{d}/av.mp4'
    subprocess.run(['ffmpeg', '-y', '-v', 'error', '-nostdin', '-framerate', str(FPS), '-i', f'{d}/f_%05d.png', '-i', f'{d}/audio.wav',
                    '-c:v', 'libx264', '-pix_fmt', 'yuv420p', '-crf', '18', '-c:a', 'aac', '-b:a', '160k', '-shortest', tmp],
                   check=True)
    subprocess.run(['ffmpeg', '-y', '-v', 'error', '-nostdin', '-i', tmp, '-i', f'{d}/subs.srt', '-map', '0', '-map', '1',
                    '-c', 'copy', '-c:s', 'mov_text', '-metadata:s:s:0', 'language=eng', out], check=True)
    print(f'{scene_name}: {done} frames, {total:.1f} s -> {out}', flush=True)
    return out, starts


def join(paths, out):
    lst = out + '.txt'
    with open(lst, 'w') as fh:
        for p in paths:
            fh.write(f"file '{p}'\n")
    subprocess.run(['ffmpeg', '-y', '-v', 'error', '-nostdin', '-f', 'concat', '-safe', '0', '-i', lst, '-map', '0', '-c', 'copy', out],
                   check=True)
