import re,sys
for f in sys.argv[1:]:
    t=open(f).read(); print('=====',f)
    t=re.sub(r'/-.*?-/','',t,flags=re.S)
    for m in re.finditer(r'^(?:noncomputable )?(?:theorem|lemma|def|structure)\s.*?(?=\n(?:noncomputable )?(?:theorem|lemma|def|structure|end|section|namespace|open|variable|private|/-)|\Z)',t,re.S|re.M):
        s=m.group(0)
        if not re.match(r'(noncomputable )?(def|structure)',s): s=re.split(r':=\s*(?:by)?\s*(?:\n|$)|:= ',s)[0]
        print(re.sub(r'\s+',' ',s)[:330])
