import os,sys
sys.setrecursionlimit(10000)

def solve_one(U,sets):
    full=(1<<U)-1
    sets=list({s for s in sets if s})
    union=0
    for s in sets: union|=s
    if union!=full: return -1
    if full in sets: return 1
    sets.sort(key=lambda s:-s.bit_count())
    kept=[]
    for s in sets:
        if any(s|t==t for t in kept): continue
        kept.append(s)
    sets=kept
    elem=[[] for _ in range(U)]
    for s in sets:
        m=s
        while m:
            b=m&-m; elem[b.bit_length()-1].append(s); m^=b
    # upper bounds: greedy variants
    def greedy(score_pow=1,seed=0):
        unc=full;c=0;rng=seed
        while unc:
            best=0;bs=-1.0
            for s in sets:
                g=(s&unc).bit_count()
                if not g: continue
                sc=g**score_pow
                if seed:
                    rng=(rng*1103515245+12345)&0x7fffffff
                    sc*=0.85+0.3*(rng/0x7fffffff)
                if sc>bs: bs=sc;best=s
            unc&=~best;c+=1
        return c
    ub=min(greedy(1),greedy(2),greedy(0.5))
    for seed in range(1,25):
        v=greedy(1,seed*7919)
        if v<ub: ub=v
    maxsz=sets[0].bit_count()
    lb=(U+maxsz-1)//maxsz
    # packing lower bounds, several element orders
    base=sorted(range(U),key=lambda e:len(elem[e]))
    orders=[base,base[::-1]]
    rng=12345
    for _ in range(14):
        o=base[:]
        for i in range(U-1,0,-1):
            rng=(rng*1103515245+12345)&0x7fffffff
            j=rng%(i+1); o[i],o[j]=o[j],o[i]
        orders.append(o)
    for o in orders:
        blocked=0;cnt=0
        for e in o:
            if (blocked>>e)&1: continue
            cnt+=1
            for s in elem[e]: blocked|=s
        if cnt>lb: lb=cnt
    if lb>=ub: return ub
    def feasible(k):
        def dfs(unc,depth):
            if not unc: return True
            rem=k-depth
            if rem==0: return False
            if unc.bit_count()>rem*maxsz: return False
            # uncovered element with fewest covering sets
            best_e=-1;bn=999;m=unc
            while m:
                b=m&-m;e=b.bit_length()-1;m^=b
                n=len(elem[e])
                if n<bn: bn=n;best_e=e
                if n==1: break
            for s in elem[best_e]:
                if dfs(unc&~s,depth+1): return True
            return False
        return dfs(full,0)
    for k in range(lb,ub):
        if feasible(k): return k
    return ub

def main():
    inp=None;outp=None
    if os.path.isdir('/input'):
        for f in os.listdir('/input'):
            if f.endswith('.in'):
                inp='/input/'+f; outp='/output/'+f[:-3]+'.out'; break
    data=open(inp,'rb').read() if inp else sys.stdin.buffer.read()
    nums=list(map(int,data.split()))
    if not nums: return
    T=nums[0];i=1;ans=[]
    for _ in range(T):
        U=nums[i];M=nums[i+1];i+=2;sets=[]
        for _ in range(M):
            k=nums[i];i+=1;mask=0
            for e in nums[i:i+k]: mask|=1<<e
            i+=k;sets.append(mask)
        ans.append(str(solve_one(U,sets)))
    out=('\n'.join(ans)+'\n').encode()
    if outp:
        os.makedirs('/output',exist_ok=True); open(outp,'wb').write(out)
    else: sys.stdout.buffer.write(out)
if __name__=='__main__': main()
