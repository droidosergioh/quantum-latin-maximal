from itertools import product, permutations, combinations
from collections import Counter
import sys
def regular(n,dihedral):
    # action by permutations of n points or by symmetries of a regular pentagon
    if dihedral:
        group=[tuple((a+sgn*x)%5 for x in range(5)) for sgn in (1,-1) for a in range(5)]
    else:
        group=[tuple((x+a)%n for x in range(n)) for a in range(n)]
    left=[[group.index(tuple(g[x] for x in h)) for h in group] for g in group]
    masks=[]
    for a in range(1<<n):
        if a&1 or not 2<=a.bit_count()<=n-3: continue
        row=[{left[g][x] for x in range(n) if (a>>x)&1} for g in range(n)]
        col=[{g for g in range(n) if x in row[g]} for x in range(n)]
        if all(len(x&y)!=1 for z in [row,col] for x,y in combinations(z,2)):
            masks.append(a)
    labels=[(a,b) for a in masks for b in masks if a&b==0]
    print(n,dihedral,'masks',len(masks),'used',len(set(a for a,b in labels)),'labels',len(labels),'shapes',Counter((a.bit_count(),b.bit_count()) for a,b in labels))
    if n==11:
        print(labels)
        S={x for x in range(n) if (labels[0][0]>>x)&1}
        print(S,{-x%n for x in S})
        weights=Counter()
        for d in range(1,6):
            pairs=[(x,y) for x,y in product(S,repeat=2) if (x-y)%11==d]
            assert len(pairs)==2
            if pairs[0][0]!=pairs[1][1]: pairs.reverse()
            (s,t),(v,u)=pairs
            assert u==s
            weights[s]+=2; weights[t]-=1; weights[v]-=1
            print(d,pairs)
        print('phase coefficients',weights, 'RHS', 5*11, 'pi')
        assert not any(weights.values())
    with open(f'reg-{n}-{int(dihedral)}.data','w') as f:
        print(n,len(labels),file=f)
        for t in left:print(*t,file=f)
        for a,b in labels:print(a,b,file=f)
for n in [10,11]:
    regular(n,False)
    if n==10:regular(n,True)
