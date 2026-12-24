import os,sys
sys.setrecursionlimit(10000)
ITERS=35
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
        for t in kept:
            if s|t==t: break
        else: kept.append(s)
    sets=kept
    # element reduction
    sig=[0]*U
    for j,s in enumerate(sets):
        m=s
        while m:
            b=m&-m; sig[b.bit_length()-1]|=1<<j; m^=b
    keep_e=[];kept_sigs=[]
    for e in sorted(range(U),key=lambda e:sig[e].bit_count()):
        se=sig[e]
        if any(se&ks==ks for ks in kept_sigs): continue
        kept_sigs.append(se); keep_e.append(e)
    if len(keep_e)<U:
        remap={e:i for i,e in enumerate(sorted(keep_e))}
        newsets=set()
        for s in sets:
            ns=0;m=s
            while m:
                b=m&-m;e=b.bit_length()-1;m^=b
                if e in remap: ns|=1<<remap[e]
            if ns: newsets.add(ns)
        U=len(keep_e); full=(1<<U)-1; sets=sorted(newsets,key=lambda s:-s.bit_count())
        kept=[]
        for s in sets:
            for t in kept:
                if s|t==t: break
            else: kept.append(s)
        sets=kept
    elem=[[] for _ in range(U)];conf=[0]*U;setelems=[]
    for s in sets:
        els=[];m=s
        while m:
            b=m&-m;e=b.bit_length()-1;elem[e].append(s);conf[e]|=s;els.append(e);m^=b
        setelems.append(els)
    deg=[len(elem[e]) for e in range(U)]
    unc=full;ub=0
    while unc:
        bc=-1
        for st in sets:
            c=(st&unc).bit_count()
            if c>bc: bc=c;best=st
        unc&=~best;ub+=1
    maxsz=sets[0].bit_count();lb=(U+maxsz-1)//maxsz
    pack_order=sorted(range(U),key=lambda e:deg[e])
    for order in (pack_order,pack_order[::-1]):
        blocked=0;cnt=0
        for e in order:
            if (blocked>>e)&1: continue
            cnt+=1;blocked|=conf[e]
        if cnt>lb: lb=cnt
    if lb>=ub: return ub
    # dual weights via gradient ascent
    w=[1.0/maxsz]*U
    for it in range(ITERS):
        lr=0.8/(U*(1+it*0.05))
        grad=[1.0]*U
        for els in setelems:
            tot=0.0
            for e in els: tot+=w[e]
            if tot>1.0:
                pen=10.0*(tot-1.0)
                for e in els: grad[e]-=pen
        for e in range(U):
            v=w[e]+lr*grad[e]
            w[e]=v if v>0 else 0.0
    mx=0.0
    for els in setelems:
        tot=sum(w[e] for e in els)
        if tot>mx: mx=tot
    if mx>1.0: w=[x/mx for x in w]
    D=1000
    wi=[int(x*D) for x in w]  # floor keeps feasible-ish (scaled)
    # verify feasibility with wi: set sum <= D ? floor ensures <= D*mx/mx = D approx; check
    # chunk tables 8-bit
    nch=(U+7)//8
    tables=[]
    for c in range(nch):
        tab=[0]*256
        for mask in range(1,256):
            b=mask&-mask;bit=b.bit_length()-1;e=c*8+bit
            tab[mask]=tab[mask^b]+(wi[e] if e<U else 0)
        tables.append(tab)
    while len(tables)<5: tables.append([0]*256)
    root_w=sum(wi)
    lb2=(root_w+D-1)//D
    if lb2>lb: lb=lb2
    if lb>=ub: return ub
    t0,t1,t2,t3,t4=tables
    def wsum0(g):
        return t0[g&255]+t1[g>>8&255]+t2[g>>16&255]+t3[g>>24&255]+t4[g>>32&255]
    unc=full;c=0
    while unc:
        bw=-1
        for st in sets:
            g=st&unc;wv=t0[g&255]+t1[g>>8&255]+t2[g>>16&255]+t3[g>>24&255]+t4[g>>32&255]
            if wv>bw: bw=wv;best=st
        unc&=~best;c+=1
    if c<ub: ub=c
    if lb>=ub: return ub
    elem_sorted=[sorted(elem[e],key=lambda s:-wsum0(s)) for e in range(U)]

    def beam_find(k,B):
        states=[full]
        for depth in range(k):
            cand={}
            for unc in states:
                for e in pack_order:
                    if unc>>e&1: best_e=e;break
                gs0={s&unc for s in elem_sorted[best_e]}
                gs=[]
                for g in sorted(gs0,key=int.bit_count,reverse=True):
                    if any(g|h==h for h in gs): continue
                    gs.append(g)
                for g in gs[:5]:
                    r=unc&~g
                    if not r: return True
                    if r not in cand:
                        cand[r]=t0[r&255]+t1[r>>8&255]+t2[r>>16&255]+t3[r>>24&255]+t4[r>>32&255]
            if not cand: return False
            states=sorted(cand,key=cand.get)[:B]
        return False
    def wsum(g):
        return t0[g&255]+t1[g>>8&255]+t2[g>>16&255]+t3[g>>24&255]+t4[g>>32&255]
    failed={}
    pack_bits=[(1<<e,e) for e in pack_order]
    def feasible(k):
        Dloc=D;ms=maxsz;es=elem_sorted;pb=pack_bits;cf=conf;fl=failed
        a0,a1,a2,a3,a4=t0,t1,t2,t3,t4
        def dfs(unc,rem,wleft,pc):
            if not unc: return True
            if rem==0 or wleft>rem*Dloc or pc>rem*ms: return False
            prev=fl.get(unc,-1)
            if prev>=rem: return False
            if rem<=2:
                blocked=0;cnt=0
                for bit,e in pb:
                    if unc&bit and not blocked&bit:
                        cnt+=1
                        if cnt>rem:
                            if rem>prev: fl[unc]=rem
                            return False
                        blocked|=cf[e]
            for bit,e in pb:
                if unc&bit: best_e=e;break
            gs=[];ws=[];ps=[]
            for st in es[best_e]:
                g=st&unc
                for h in gs:
                    if g|h==h: break
                else:
                    gs.append(g);ws.append(a0[g&255]+a1[g>>8&255]+a2[g>>16&255]+a3[g>>24&255]+a4[g>>32&255]);ps.append(g.bit_count())
            rem1=rem-1
            for idx in range(len(gs)):
                if dfs(unc&~gs[idx],rem1,wleft-ws[idx],pc-ps[idx]): return True
            if rem>prev: fl[unc]=rem
            return False
        return dfs(full,k,root_w,U)
    for k in range(lb,ub):
        if k>lb and beam_find(k,30): return k
        if feasible(k): return k
    return ub
def main():
    inp=None;outp=None
    if os.path.isdir('/input'):
        for f in os.listdir('/input'):
            if f.endswith('.in'): inp='/input/'+f;outp='/output/'+f[:-3]+'.out';break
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
        os.makedirs('/output',exist_ok=True);open(outp,'wb').write(out)
    else: sys.stdout.buffer.write(out)
if __name__=='__main__': main()
