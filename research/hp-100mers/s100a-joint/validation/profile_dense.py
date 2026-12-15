"""Time disjoint parts of a dense sample. Compare counts with uninstrumented runs."""
from pathlib import Path
import time
p=Path(__file__).with_name('dense.py')
s=p.read_text()
point='    stats=np.zeros(12,np.int64)'
assert s.count(point)==1
code="""    costs=dict(score=0.,word_late=0.,late=0.,place=0.)
    env=m['boards'].__globals__
    def timed(name,fn):
        def run(*args,**kw):
            t=time.process_time()
            out=fn(*args,**kw)
            costs[name]+=time.process_time()-t
            return out
        return run
    env['_standard_score']=m['score']=timed('score',m['score'])
    for name in ('word_late','late','place'):
        env[name]=timed(name,env[name])"""
# word_late may call late on fallback boards. Charge these to word_late only.
code=code.replace('            out=fn(*args,**kw)','''            if name=='word_late':prev=costs['late']
            out=fn(*args,**kw)
            if name=='word_late':costs['late']=prev''')
end='    totals.append(int(stats[3]))'
show="""    costs['other']=elapsed-sum(costs.values())
    print('CPU by phase',*(f'{key}={val:.3f}' for key,val in costs.items()),flush=True)"""
assert s.count(end)==1
exec(compile(s.replace(point,code+'\n'+point).replace(end,show+'\n'+end),str(p),'exec'),dict(__name__='profile',__file__=str(p)))
