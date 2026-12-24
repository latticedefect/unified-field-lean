import sys,re
def ns_at(path,line):
    stack=[]
    for i,l in enumerate(open(path).read().split('\n'),1):
        if i>=line: break
        m=re.match(r'^namespace\s+(\S+)',l)
        if m: stack.append(('ns',m.group(1)))
        m=re.match(r'^section(\s+(\S+))?',l)
        if m: stack.append(('sec',m.group(2)))
        m=re.match(r'^end(\s+(\S+))?\s*$',l)
        if m and stack: stack.pop()
    return '.'.join(n for k,n in stack if k=='ns')
for arg in sys.argv[1:]:
    p,l=arg.rsplit(':',1)
    print(arg, '->', ns_at(p,int(l)))
