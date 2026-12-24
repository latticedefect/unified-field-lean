import sys,subprocess
moved,flat=sys.argv[1],sys.argv[2]
s=subprocess.run(['git','show','HEAD:'+moved],capture_output=True,text=True,check=True).stdout
lines=s.split('\n')
doc=''
i=s.find('/-!\n# ')
if i>=0:
    j=s.index('-/',i)+2; doc=s[i:j]
prints=[l for l in lines if l.startswith('#print axioms')]
flatmod=flat[:-5].replace('/','.')
out=['import '+flatmod,'']
if doc: out+=[doc,'']
out+=['-- Every declaration of this module is in `%s` (the same file, its import lines mapped to the' % flatmod,
      "-- tree's modules)."]
if prints: out+=['']+prints
open(moved,'w').write('\n'.join(out)+'\n')
