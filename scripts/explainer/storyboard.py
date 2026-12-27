"""Write STORYBOARD_3B1B.md from the section modules, so the words, the pictures and the sources are the ones in the video.

  /usr/local/bin/sage -python scripts/explainer/storyboard.py
"""
import importlib, os, sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import engine  # noqa: E402
from render import PARTS  # noqa: E402

NAMES = {1: 'Part I · What fell', 2: 'Part II · How they were proved', 3: 'Part III · How they are connected',
         4: 'Part IV · Deeper: Turok and the turn that changes time', 5: 'Part V · Deeper: Penrose and what light sees'}
ROMAN = {1: 'I', 2: 'II', 3: 'III', 4: 'IV', 5: 'V'}


def main():
    head = open(f'{HERE}/STORYBOARD_HEAD.md').read().rstrip()
    out = [head]
    for part, ids in PARTS.items():
        out.append(f'\n---\n\n# {NAMES[part]}\n')
        for k, sid in enumerate(ids, 1):
            mod = importlib.import_module(f'sec.{sid}')
            doc = (mod.__doc__ or '').strip()
            idea, _, rest = doc.partition('\nClaims')                # 'Claims:' or 'Claims (what the letters mean):'
            claims, _, changed = rest.partition('\nChanged from the last cut:')
            key, _, claims = claims.partition('\n- ')
            key = ' '.join(key.split()).rstrip(':').strip()
            assert claims.strip(), f'{sid}: no claims found'
            claims = '- ' + claims
            out.append(f"## {ROMAN[part]}.{k} {mod.TITLE} (`sec/{sid}.py`)\n")
            out.append('**The idea.** ' + ' '.join(idea.split()) + '\n')
            out.append('**Voice.** ' + ' '.join(engine.beat(b)[0] for b in mod.BEATS) + '\n')
            out.append('**What rests on what.**' + (f' {key}' if key else '') + '\n\n' + claims.strip('\n') + '\n')
            if changed.strip():
                out.append('**Changed from the last cut.** ' + ' '.join(changed.split()) + '\n')
    with open(f'{HERE}/STORYBOARD_3B1B.md', 'w') as fh:
        fh.write('\n'.join(out) + '\n')


if __name__ == '__main__':
    main()
