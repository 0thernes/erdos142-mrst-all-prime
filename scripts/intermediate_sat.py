# SPDX-License-Identifier: MIT OR Apache-2.0
"""Direct AP CNF with redundant signed at-most-two surplus counters.
Uses independent PySAT cardinality ladder. No Lean masks or trie.
"""
import time,json,sys
from hashlib import sha256
from pathlib import Path
from pysat.solvers import Solver
from pysat.card import CardEnc,EncType
def check(p):
 if not __debug__:raise SystemExit("Run without -O")
 n=p*(p-1)+3
 clauses=[list(range(i,i+p*d,d)) for d in range(1,1+(n-1)//(p-1)) for i in range(1,n-(p-1)*d+1)]
 assert all(len(e)==p and min(e)>0 and max(e)<=n for e in clauses)
 edges=len(clauses)
 sites=[1,2]+[q*p for q in range(1,p)]
 assert len(sites)==p+1 and all(set(e).intersection(sites) for e in clauses if e[-1]<n)
 assert not all(set(e).intersection(sites) for e in clauses)
 top=n
 for gap in (1,p-1):
    surplus=list(range(n-2,n+1))
    covered=[]
    for j in range(p-1):
        b=[1+(j*p if gap==1 else j)+k*gap for k in range(p)]
        assert b in clauses
        covered.extend(b)
        # Each occupied slot except the first is a surplus hit.
        seen=0
        for x in b:
            if seen==0:
                seen=x
                continue
            top+=1;y=top  # y iff seen and x
            clauses.extend([[-seen,-x,y],[seen,-y],[x,-y]])
            surplus.append(y)
            top+=1;y=top  # y iff seen or x
            clauses.extend([[seen,x,-y],[-seen,y],[-x,y]])
            seen=y
    assert sorted(covered)==list(range(1,n-2))
    enc=CardEnc.atmost(lits=surplus,bound=2,top_id=top,encoding=EncType.seqcounter)
    top=enc.nv
    clauses.extend(enc.clauses)
 digest=sha256(json.dumps(clauses,separators=(',',':')).encode()).hexdigest()
 t=time.perf_counter()
 with Solver(name='cadical195',bootstrap_with=clauses) as s:
    assert s.solve() is False
    stats=s.accum_stats()
 # Removing all last-site APs recovers a feasible problem.
 with Solver(name='cadical195',bootstrap_with=[e for i,e in enumerate(clauses) if i>=edges or e[-1]!=n]) as s:
    assert s.solve(assumptions=sites) is True
 return dict(p=p,N=n,choices=p+1,aps=edges,clauses=len(clauses),variables=top,sha256=digest,solver='cadical195',unsat=True,without_endpoint_sat=True,elapsed=round(time.perf_counter()-t,3),**stats)
if __name__=='__main__':
 if not __debug__:raise SystemExit("run without -O")
 for p in [11,13,17,19,23]:
    print(json.dumps(check(p)),flush=True)
