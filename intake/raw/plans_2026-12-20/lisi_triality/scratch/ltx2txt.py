import sys,re,html
from html.parser import HTMLParser
src,out=sys.argv[1],sys.argv[2]
s=open(src,encoding='utf-8',errors='replace').read()
# keep only article body
m=re.search(r'<article.*?</article>',s,re.S)
s=m.group(0) if m else s
class P(HTMLParser):
    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.out=[];self.skip=0;self.stack=[]
        self.eqlabel=None
    def handle_starttag(self,tag,a):
        a=dict(a);cls=a.get('class','') or ''
        if self.skip:
            self.skip+=1 if tag not in('img','br','hr','meta','link','input') else 0
            return
        if tag=='math':
            alt=a.get('alttext','')
            disp=a.get('display')=='block'
            self.out.append((' $$'+alt+'$$ ') if disp else (' $'+alt+'$ '))
            self.skip=1;return
        if tag in('h1','h2','h3','h4','h5','h6'):
            self.out.append('\n\n'+'#'*int(tag[1])+' ')
        if tag in('p','div') and ('ltx_para' in cls or 'ltx_p' in cls):
            self.out.append('\n')
        if tag=='table' and 'ltx_equation' in cls:
            self.out.append('\n[EQ] ')
        if tag=='span' and 'ltx_tag_equation' in cls:
            self.out.append(' <<TAG ')
            self.stack.append('tag')
        else:
            self.stack.append(None)
        if tag in('li',):self.out.append('\n - ')
        if tag=='figcaption':self.out.append('\n[FIG] ')
        if tag=='tr':self.out.append('\n')
        if tag=='td':self.out.append(' | ')
    def handle_endtag(self,tag):
        if self.skip:
            self.skip-=1;return
        if self.stack:
            t=self.stack.pop()
            if t=='tag':self.out.append('>> ')
        if tag in('h1','h2','h3','h4','h5','h6'):self.out.append('\n')
    def handle_data(self,d):
        if self.skip:return
        self.out.append(d)
p=P();p.feed(s)
t=''.join(p.out)
t=re.sub(r'[ \t]+',' ',t);t=re.sub(r'\n\s*\n\s*\n+','\n\n',t)
open(out,'w').write(t)
print(len(t))
