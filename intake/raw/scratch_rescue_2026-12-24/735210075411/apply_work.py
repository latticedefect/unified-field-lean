import sys
exec(open(sys.argv[1]).read())
for p,f in EDITS.items():
    t=open(p,encoding='utf-8').read(); open(p,'w',encoding='utf-8').write(f(t)); print('working copy:',p)
