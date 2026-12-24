import re,sys
# print docstrings, definitions in full, theorem statements without proofs
for f in sys.argv[1:]:
    print("=====",f)
    L=open(f).read().split('\n');i=0;mode=None
    while i<len(L):
        l=L[i]
        if l.startswith(('/-!','/--')):
            while True:
                print(i+1,L[i]); 
                if '-/' in L[i]: break
                i+=1
        elif re.match(r'(@\[.*\] )?(private |protected |noncomputable )?(theorem|lemma|instance)\b',l):
            while True:
                print(i+1,L[i])
                if ':=' in L[i] and re.search(r':=( by)?\s*(fun.*|⟨.*|by.*)?$',L[i]) or i+1>=len(L) or L[i+1]=='' : break
                i+=1
        elif re.match(r'(@\[.*\] )?(private |protected |noncomputable )?(def|abbrev|structure|inductive|class)\b',l) or l.startswith(('variable','local','attribute','open')):
            while L[i].strip():
                print(i+1,L[i]); i+=1
        i+=1
