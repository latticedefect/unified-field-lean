import sys,re,html
s=open(sys.argv[1],encoding='utf-8').read()
m=re.search(r'name="description" content="(.*?)"/?>',s,re.S)
print(html.unescape(m.group(1)) if m else '');print('=====')
b=re.sub(r'<script.*?</script>|<style.*?</style>','',s,flags=re.S)
print('\n'.join(sorted(set(re.findall(r'href="([^"]+)"',b)))));print('=====')
t=html.unescape(re.sub(r'<[^>]+>','\n',b));t=re.sub(r'\n\s*\n+','\n',t)
print(len(t));print(t[:12000])
