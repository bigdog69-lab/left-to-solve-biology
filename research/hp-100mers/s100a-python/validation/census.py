import sys,time,resource
from pathlib import Path
exec(Path(sys.argv[1]).read_text().split('def main():')[0])
totals=np.zeros(7,np.int64)
groups=0
start=time.process_time()
for a,e,u,v in buckets():
    L=prepare(u,True);R=prepare(v,False)
    saved=[]
    G,H,w=census(L,R,a,saved,_upper_odd(u,v))
    groups+=1
    totals+=w
    print(a,e,v[0,1],len(u),len(v),w.tolist(),int(totals[2]),round(time.process_time(),2),flush=True)
    del L,R,G,H,saved,u,v
print('complete',groups,totals.tolist(),round(time.process_time()-start,3),resource.getrusage(resource.RUSAGE_SELF).ru_maxrss)
