"""Live miniatures: a few seconds of one section, drawn small, for the sections that look back (p1_question, p2_endings, p3_one).

  paths = ensure(work, [('p1_riemann', 4, 1.0, 5.0, 40), ...])       # in prepare(work): section, beat, from second, to second, frames
  tile(ax, clip('p1_riemann', 4, 1.0, 5.0, 40), t, cx, cy, width, a)  # in draw: plays forward and back

A clip is redrawn when its section's file changes.
"""
import hashlib, importlib, os
from functools import lru_cache
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
DPI = 45                                               # 576 x 324


def _name(spec):
    sid = spec[0]
    src = open(f'{HERE}/sec/{sid}.py', 'rb').read()
    return f'clip_{sid}_' + hashlib.sha1(src + repr(tuple(spec)).encode() + bytes([DPI])).hexdigest()[:12] + '.npy'


def _draw(args):
    sid, times, starts, ends, work = args
    os.environ['EXPLAINER_WORK'] = work
    import matplotlib
    matplotlib.use('Agg')
    import matplotlib.pyplot as plt
    import engine
    engine.setup_style(matplotlib)
    mod = importlib.import_module(f'sec.{sid}')
    out = []
    for t in times:
        fig = plt.figure(figsize=(engine.W / 100, engine.H / 100), dpi=DPI)
        fig.patch.set_facecolor(getattr(mod, 'BG', engine.BG))
        mod.draw(fig, t, engine.Beats(starts, ends, t))
        fig.canvas.draw()
        out.append(np.asarray(fig.canvas.buffer_rgba())[..., :3].copy())
        plt.close(fig)
    return np.stack(out)


def ensure(work, specs, workers=6):
    from multiprocessing import get_context
    import engine
    os.makedirs(f'{work}/data', exist_ok=True)
    jobs, paths = [], []
    for spec in specs:
        sid, beat, s0, s1, n = spec
        path = f'{work}/data/{_name(spec)}'
        if os.path.exists(path):
            continue
        mod = importlib.import_module(f'sec.{sid}')
        if hasattr(mod, 'prepare'):
            mod.prepare(work)
        starts, ends, _, _ = engine.voice(mod.BEATS, work, sid)
        jobs.append((sid, [starts[beat] + s0 + (s1 - s0) * k / max(1, n - 1) for k in range(n)], starts, ends, work))
        paths.append(path)
    if jobs:
        os.environ['PYTHONPATH'] = HERE + os.pathsep + os.environ.get('PYTHONPATH', '')
        with get_context('spawn').Pool(min(workers, len(jobs))) as pool:
            for path, arr in zip(paths, pool.imap(_draw, jobs)):
                np.save(path, arr)


@lru_cache(maxsize=None)
def clip(sid, beat, s0, s1, n):
    return np.load(f"{os.environ['EXPLAINER_WORK']}/data/{_name((sid, beat, s0, s1, n))}")


def tile(ax, frames, t, cx, cy, w, a=1.0, seconds=None, border=None, zorder=2):
    """The miniature, centred at (cx, cy), w world units wide; plays forward and back over `seconds` each way."""
    import matplotlib.patches as mp
    if a <= 0:
        return
    n = len(frames)
    seconds = seconds or n / 8
    u = (t / seconds) % 2
    k = int(round((u if u <= 1 else 2 - u) * (n - 1)))
    h = w * 9 / 16
    xl, yl = ax.get_xlim(), ax.get_ylim()
    ax.imshow(frames[k], extent=(cx - w / 2, cx + w / 2, cy - h / 2, cy + h / 2), alpha=min(1, a), interpolation='bilinear', zorder=zorder, aspect='auto')
    ax.set_xlim(*xl)
    ax.set_ylim(*yl)
    if border:
        ax.add_patch(mp.FancyBboxPatch((cx - w / 2, cy - h / 2), w, h, boxstyle='round,pad=0,rounding_size=0.12', fill=False, ec=border, lw=2,
                                       alpha=min(1, a), zorder=zorder + 0.1))
