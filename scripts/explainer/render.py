"""Render the animated explainer from its section modules (sec/<id>.py), in the order below.

  /usr/local/bin/sage -python scripts/explainer/render.py <workdir> <part 1..5> [section ids]
  /usr/local/bin/sage -python scripts/explainer/render.py <workdir> <part 1..5> --join      join the sections already rendered

One mp4 per section in <workdir>, joined into <workdir>/explainer_part<N>.mp4 with a chapter per section when no ids are given.
A stopped render goes on where it was. The frames are deleted once the section is joined (EXPLAINER_KEEP=1 keeps them).
EXPLAINER_DPI (150: 1920 x 1080), EXPLAINER_FPS (30), EXPLAINER_WORKERS (8), EXPLAINER_MAX_MB (90: the joined part is encoded to fit).
"""
import importlib, os, sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

PARTS = {
    1: ['p1_burst', 'p1_riemann', 'p1_abc', 'p1_bsd', 'p1_yangmills', 'p1_fluids', 'p1_question'],
    2: ['p2_balance', 'p2_code', 'p2_tensor', 'p2_price', 'p2_alpoge', 'p2_grh', 'p2_beal', 'p2_bsd', 'p2_yangmills', 'p2_fluids',
        'p2_endings'],
    3: ['p3_object', 'p3_quadratic', 'p3_kerr', 'p3_penrose', 'p3_focus', 'p3_modular', 'p3_billiard', 'p3_ricci', 'p3_knot', 'p3_gap', 'p3_ladder',
        'p3_euler', 'p3_one'],
    4: ['p4_turn', 'p4_heat', 'p4_flip', 'p4_sheets', 'p4_table', 'p4_gas', 'p4_vacuum', 'p4_mirror', 'p4_orbits', 'p4_angles'],
    5: ['p5_aeon', 'p5_process', 'p5_stairs', 'p5_flux', 'p5_codes', 'p5_circle', 'p5_fold', 'p5_icosian', 'p5_amplitude', 'p5_twistor', 'p5_glue', 'p5_positive', 'p5_tree'],
}


def main():
    work, part = os.path.abspath(sys.argv[1]), int(sys.argv[2])
    ids = [a for a in sys.argv[3:] if a != '--join']
    only_join = '--join' in sys.argv
    os.makedirs(work, exist_ok=True)
    os.environ['EXPLAINER_WORK'] = work
    os.environ['PYTHONPATH'] = HERE + os.pathsep + os.environ.get('PYTHONPATH', '')
    import engine
    outs, titles = [], []
    for sid in ids or PARTS[part]:
        mod = importlib.import_module(f'sec.{sid}')
        out = f'{work}/{sid}.mp4'
        if not only_join:
            if hasattr(mod, 'prepare'):
                mod.prepare(work)
            out, _ = engine.render_scene(f'sec.{sid}', 'draw', mod.BEATS, work, captions=False, tag=sid)
        outs.append(out)
        titles.append(mod.TITLE)
    if not ids:
        engine.join(outs, f'{work}/explainer_part{part}.mp4', titles, max_mb=float(os.environ.get('EXPLAINER_MAX_MB', 90)))
        print(f'{work}/explainer_part{part}.mp4')


if __name__ == '__main__':
    main()
