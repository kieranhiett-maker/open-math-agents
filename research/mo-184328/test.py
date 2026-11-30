from enumerate import representatives
from itertools import permutations, product
from math import factorial
for n,d in [(0,0),(0,3),(3,0),(1,3),(4,1),(4,2),(3,3),(5,2)]:
    ps=list(permutations(range(n))); reps=list(representatives(n,d))
    def conjugates(s):
        for p in ps:
            inv=[p.index(i) for i in range(n)]
            yield tuple(tuple(p[q[inv[i]]] for i in range(n)) for q in s)
    unseen=set(product(ps,repeat=d))
    for s in reps:
        orbit=set(conjugates(s))
        assert orbit<=unseen
        unseen-=orbit
    assert not unseen
    print(n,d,len(reps))
