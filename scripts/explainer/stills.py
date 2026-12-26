"""Look at a section before rendering it.

  /usr/local/bin/sage -python scripts/explainer/stills.py <workdir> <section id> 2.5 3 0:0.8        full-size stills (1280 x 720)
  /usr/local/bin/sage -python scripts/explainer/stills.py <workdir> <section id> --sheet 24 [a b]   a contact sheet of 24 moments,
                                                                            evenly spaced over the section (or from beat a to beat b)
A still is asked for as <beat> (its middle), <beat>.<tenths of the way through it>, or <beat>:<seconds after it starts>.
Writes to <workdir>/stills/ and prints the paths. The first line printed lists each beat's start and length.
"""
import importlib, os, sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
os.environ.setdefault('EXPLAINER_DPI', '100')
import matplotlib  # noqa: E402
matplotlib.use('Agg')
import matplotlib.pyplot as plt  # noqa: E402
import engine  # noqa: E402


def main():
    if len(sys.argv) < 3 or not sys.argv[1].strip():
        sys.exit(__doc__)
    work, sid, args = os.path.abspath(sys.argv[1]), sys.argv[2], sys.argv[3:]
    os.makedirs(f'{work}/stills', exist_ok=True)
    os.environ['EXPLAINER_WORK'] = work
    mod = importlib.import_module(f'sec.{sid}')
    if hasattr(mod, 'prepare'):
        mod.prepare(work)
    starts, ends, total, _ = engine.voice(mod.BEATS, work, sid)
    print(f'{sid}: {total:.1f} s;', ' '.join(f'{i}@{s:.1f}+{e - s:.1f}' for i, (s, e) in enumerate(zip(starts, ends))))
    engine.setup_style(matplotlib)

    def shot(t, dpi):
        fig = plt.figure(figsize=(engine.W / 100, engine.H / 100), dpi=dpi)
        fig.patch.set_facecolor(getattr(mod, 'BG', engine.BG))
        mod.draw(fig, t, engine.Beats(starts, ends, t))
        engine.fade(fig, t, total)
        return fig

    if args and args[0] == '--sheet':
        import io
        from PIL import Image, ImageDraw
        n = int(args[1])
        t0, t1 = (starts[int(args[2])], ends[int(args[3])]) if len(args) > 3 else (0.0, total)
        cols, w, h = 4, 480, 270
        sheet = Image.new('RGB', (cols * w, (n + cols - 1) // cols * h))
        for k in range(n):
            t = t0 + (t1 - t0) * (k + 0.5) / n
            fig, buf = shot(t, 60), io.BytesIO()
            fig.savefig(buf, dpi=60, facecolor=fig.get_facecolor())
            plt.close(fig)
            im = Image.open(buf).convert('RGB').resize((w, h))
            b = max(i for i, s in enumerate(starts) if i == 0 or s <= t)
            ImageDraw.Draw(im).text((6, 4), f'{t:.1f}s  beat {b}', fill=(255, 120, 120))
            sheet.paste(im, (k % cols * w, k // cols * h))
        out = f'{work}/stills/{sid}_sheet.png'
        sheet.save(out)
        print(out)
        return
    for a in args or [str(i) for i in range(len(starts))]:
        if ':' in a:
            i, s = a.split(':')
            t = starts[int(i)] + float(s)
        else:
            i, _, f = a.partition('.')
            t = starts[int(i)] + (ends[int(i)] - starts[int(i)]) * (float('0.' + f) if f else 0.5)
        fig = shot(t, 100)
        out = f'{work}/stills/{sid}_{a.replace(":", "s")}.png'
        fig.savefig(out, dpi=100, facecolor=fig.get_facecolor())
        plt.close(fig)
        print(out)


if __name__ == '__main__':
    main()
