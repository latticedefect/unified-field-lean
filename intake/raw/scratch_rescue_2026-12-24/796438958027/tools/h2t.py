import sys,re
from html.parser import HTMLParser
class P(HTMLParser):
    def __init__(s):
        super().__init__(convert_charrefs=True); s.o=[]; s.m=0; s.skip=0
    def handle_starttag(s,t,a):
        a=dict(a)
        if t=='math':
            if s.m==0:
                d=a.get('display')=='block'
                s.o.append((' $$' if d else ' $')+(a.get('alttext') or '')+('$$ ' if d else '$ '))
            s.m+=1
        if t in('script','style'): s.skip+=1
        if t in('p','div','section','tr','h1','h2','h3','h4','h5','li','figure','table'): s.o.append('\n')
    def handle_endtag(s,t):
        if t=='math': s.m=max(0,s.m-1)
        if t in('script','style'): s.skip=max(0,s.skip-1)
        if t in('p','tr','h1','h2','h3','h4','h5','li','figure'): s.o.append('\n')
    def handle_data(s,d):
        if s.m==0 and s.skip==0: s.o.append(d)
p=P(); p.feed(open(sys.argv[1],encoding='utf-8').read())
t=''.join(p.o)
t=re.sub(r'\\displaystyle','',t); t=re.sub(r'[ \t]+',' ',t); t=re.sub(r'\n\s*\n+','\n',t)
open(sys.argv[2],'w').write(t)
