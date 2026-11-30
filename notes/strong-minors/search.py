"""Find high-weight strong edge cliques on subgraphs of small triangulations."""
import json,sys,itertools
from pathlib import Path
from concurrent.futures import ProcessPoolExecutor
import networkx as nx
from ortools.sat.python import cp_model
p=Path(__file__).resolve().parent
def solve(args):
    n,i,row,d,threshold,secs=args
    g=nx.from_graph6_bytes(row)
    es=list(g.edges); pairs=list(itertools.combinations(range(len(es)),2))
    model=cp_model.CpModel()
    live=[model.new_bool_var('p'+str(i)) for i in range(len(es))]
    marked=[model.new_bool_var('s'+str(i)) for i in range(len(es))]
    mass=[model.new_int_var(0,d,'w'+str(i)) for i in range(len(es))]
    index={frozenset(e):j for j,e in enumerate(es)}
    for j in range(len(es)):
        model.add(marked[j]<=live[j])
        model.add(mass[j]>=marked[j]);model.add(mass[j]<=d*marked[j])
    for a,b in pairs:
        e,f=es[a],es[b]
        if set(e)&set(f):continue
        cross=[live[index[frozenset((u,v))]] for u in e for v in f if frozenset((u,v)) in index]
        model.add(sum(cross)>=marked[a]+marked[b]-1)
    for v in g:
        model.add(sum(mass[j]+live[j]-marked[j] for j,e in enumerate(es) if v in e)<=d)
    model.add(sum(mass)>=threshold)
    solver=cp_model.CpSolver()
    solver.parameters.max_time_in_seconds=secs
    solver.parameters.num_search_workers=1
    st=solver.solve(model); status=solver.status_name(st)
    out=dict(n=n,i=i,d=d,threshold=threshold,status=status)
    if st in [cp_model.OPTIMAL,cp_model.FEASIBLE]:
        out['edges']=[[a,b,solver.value(mass[j])+solver.value(live[j])-solver.value(marked[j]),solver.value(marked[j])] for j,(a,b) in enumerate(es) if solver.value(live[j])]
        out['q']=sum(e[2] for e in out['edges'] if e[3])
    return out
if __name__=='__main__':
    n,d,goal,secs=map(int,sys.argv[1:5])
    rows=(p/f'tri{n}.g6').read_bytes().splitlines()
    results=[]
    with ProcessPoolExecutor(max_workers=4) as pool:
        for r in pool.map(solve,[(n,i,row,d,goal,secs) for i,row in enumerate(rows)]):
            results.append(r)
            if 'q' in r: print('witness',r['n'],r['i'],r['q'],flush=True)
    fn=p/f'scan-{n}-{d}-{goal}.json'
    fn.write_text(json.dumps(results),encoding='utf8')
    from collections import Counter
    print(dict(Counter(x['status'] for x in results)),flush=True)

