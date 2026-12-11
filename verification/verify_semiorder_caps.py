"""Unified standalone exact-Q verifier for Width-4 3-Semiorder Caps Closure.

Replays:
  Part I  -- Moving-predecessor sweeps (1,461 named balanced pairs + 12 narrow checks + transfer seeds),
             branching-filter penultimate floor (h_u > 2^-35), |G|<=2 exhaustive cap enumeration (3,549 caps),
             and connected 1A / 3A / 3B-shared / 1B seam fixtures.
  Part II -- All 145 exact real-simplex proof covers unconditionally closing 1B (XYTT), 3B 3-max (XYT),
             3B double-X (XXYT), and 3B double-Y (XYYT), certifying exact restrictions on 1A (DYTT),
             3B-shared (XYDT), and 3A (DYT/DDYT/DYYT), plus 7 finite cap fixtures, full-cap Cauchy-Schwarz
             scan, sharp log-concavity constant C_lc, 2^-31 rank-pinning constant, and raw-moment exclusion.

Pure Python 3 standard library only: zero floats, zero ast.Assert, byte-identical under -I -B and -O -I -B.
"""

# === PART I: Sweeps, Release Floor, Small Enumeration & Obstructions ===
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import gcd


def p1_check(condition, message):
    if not condition:
        raise ValueError(message)


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask -= bit


def close(rows):
    """Transitive closure, with no assumption on label order."""
    pred = list(rows)
    for i in range(len(pred)):
        for j, row in enumerate(pred):
            if row >> i & 1:
                pred[j] |= pred[i]
    p1_check(all(not (row >> i & 1) for i, row in enumerate(pred)), "cyclic fixture")
    return tuple(pred)


def add(a, b):
    return tuple(x+y for x,y in zip(a,b))


def scale(c, a):
    return tuple(c*x for x in a)


def mul(a, b):
    p = [0]*7
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            p[i+j] += x*y
    for i in (6,5,4):
        for j,factor in enumerate((1,-1,-1,-3)):
            p[i-4+j] += p[i]*factor
    return tuple(p[:4])


FIELD_ONE = (1,0,0,0)
ZERO = (0,0,0,0)
D = (0,1,0,0)
BWT = (0,1,1,0)
GWT = (0,0,2,1)
EWT = add(BWT,GWT)
COEF = (FIELD_ONE,D,EWT,BWT,D)
LOW_ROOT = Q(4580046149505443,10**16)
HIGH_ROOT = LOW_ROOT+Q(1,10**16)
P1_TRANSFER = ((1,1,1,0),(1,0,0,1),(0,1,0,1),(1,0,0,0))


def combine(coeffs, vectors):
    return tuple(sum(c*v[i] for c,v in zip(coeffs,vectors)) for i in range(4))


def enclosure(p, lo=LOW_ROOT, hi=HIGH_ROOT):
    return (sum(c*(lo if c >= 0 else hi)**i for i,c in enumerate(p)),
            sum(c*(hi if c >= 0 else lo)**i for i,c in enumerate(p)))


def quartic(x):
    return (((x+3)*x+1)*x+1)*x-1


# Integer interval numerators avoid multiplying giant counts by Fractions repeatedly.
RD = 10**16
RL = LOW_ROOT.numerator*(RD//LOW_ROOT.denominator)
RH = RL+1
POW_LO = tuple(RL**i*RD**(3-i) for i in range(4))
POW_HI = tuple(RH**i*RD**(3-i) for i in range(4))


def sign(p):
    if not any(p):
        return 0
    lo = sum(c*(POW_LO[i] if c >= 0 else POW_HI[i]) for i,c in enumerate(p))
    if lo > 0:
        return 1
    hi = sum(c*(POW_HI[i] if c >= 0 else POW_LO[i]) for i,c in enumerate(p))
    if hi < 0:
        return -1
    left, right = LOW_ROOT,HIGH_ROOT
    while True:
        mid = (left+right)/2
        if quartic(mid) < 0:
            left = mid
        else:
            right = mid
        a,b = enclosure(p,left,right)
        if a>0 or b<0:
            return 1 if a>0 else -1


def seam_slacks(N,X,Y,k,q):
    """Integer-count inputs in order total, last x, last y, suffix xy, y-before-x last H."""
    f = (N,Y+k,Y,X+k)
    Z = combine(f,(FIELD_ONE,BWT,GWT,D))
    v = (add(mul(D,BWT),mul(D,mul(D,D))),ZERO,GWT,ZERO)
    w = tuple(mul(mul(D,mul(D,D)),s) for s in
              ((3,3,0,0),(1,2,0,0),ZERO,(1,2,0,0)))
    nums = [combine((X+k,k),(D,BWT)),combine((Y+k,Y,k),(BWT,mul(D,D),D)),
            combine((Y+k,Y),(mul(D,D),GWT)),combine(f,v)]
    for _ in range(4):
        nums.append(combine(f,w))
        w = tuple(mul(D,combine(row,w)) for row in P1_TRANSFER)
    nums.append(combine((q+X,X+k),(FIELD_ONE,D)))
    return tuple(add(Z,scale(-3,num)) for num in nums)


SEAM_COLS = tuple(seam_slacks(*(int(i==j) for j in range(5))) for i in range(5))
SEAM_ROWS = tuple(zip(*SEAM_COLS))


def passes_seam(values):
    return all(sign(combine(values,row))>0 for row in SEAM_ROWS)


class Extensions:
    """Count an induced ideal by deleting its possible last letters."""
    def __init__(self, pred):
        self.pred = tuple(pred)
        self.full = (1<<len(pred))-1
        succ = [0]*len(pred)
        for j,row in enumerate(pred):
            for i in bits(row):
                succ[i] |= 1<<j
        self.succ = tuple(succ)
        self.cache = {0:1}

    def count(self, mask):
        if mask not in self.cache:
            self.cache[mask] = sum(self.count(mask^(1<<v)) for v in bits(mask)
                                   if not self.succ[v]&mask)
        return self.cache[mask]

    def suffix(self, word):
        mask = self.full
        for v in reversed(word):
            if self.succ[v]&mask:
                return 0
            mask ^= 1<<v
        return self.count(mask)

    def profile(self,x,y):
        return tuple(self.suffix(w) for w in ((),(x,),(y,),(x,y),(y,x)))


def condition(pred, a, b):
    """Impose a before b and close a transitively closed order."""
    if pred[a] >> b & 1 or a==b:
        return None
    if pred[b] >> a & 1:
        return pred
    extra = pred[a] | 1<<a
    return tuple(row|extra if j==b or row>>b&1 else row for j,row in enumerate(pred))


def features(pred,x,y,pair=None):
    if pair is not None:
        pred = condition(pred,*pair)
        if pred is None:
            return (0,)*5
    return Extensions(pred).profile(x,y)


def profile_and_seam(pred,x,y):
    full = features(pred,x,y)
    rev = features(pred,x,y,(y,x))
    n,px,py,k,k2 = full
    p1_check(k==k2 and rev[1]==px, "marked maxima")
    return full,(n,px,py,k,rev[0]-px)


def pair_result(pred,x,y,full,a,b):
    num = combine(features(pred,x,y,(a,b)),COEF)
    den = combine(full,COEF)
    return num,den


def balanced(num,den):
    return sign(add(scale(3,num),scale(-1,den)))>=0 and sign(add(scale(2,den),scale(-3,num)))>=0


def family(m,j,kind):
    """Old labels 1..m are zero-based in memory. Extra pivot index m."""
    rows = [(1<<max(0,i-2))-1 for i in range(m)]
    rows[2] |= 1
    rows.append(1<<(j-1))
    if kind in ('uz','uzx'):
        rows[m-3] |= 1<<m
    if kind=='uzx':
        rows[m-2] |= 1<<m
    return close(rows)


def original_pair():
    m = 65536
    j = m//2
    p1_check(Q(499,1000)<Q(j-4,m+5)<=Q(j+1,m-8)<Q(501,1000),"both original middle pairs")
    # The same linear bounds improve for both parities, using (m-1)/2 <= j <= m/2.
    p1_check(Q(m-9,2*(m+5))>Q(499,1000) and Q(m+2,2*(m-8))<Q(501,1000),
          "uniform original family bound")


def primitive(row):
    d = 0
    for a in row:
        d = gcd(d,a)
    return tuple(a//d for a in row) if d>1 else tuple(row)


def dot(a,b):
    return sum(x*y for x,y in zip(a,b))


def feasible(rows,dim):
    """Incremental halfspace feasibility. A violated row reduces to its boundary."""
    point = (1,)+(0,)*dim
    for t,row in enumerate(rows):
        if dot(point,row)>=0:
            continue
        pivot = next((i for i in range(1,dim+1) if row[i]),0)
        if not pivot:
            return None
        denom = abs(row[pivot])
        direction = 1 if row[pivot]>0 else -1
        indices = [j for j in range(dim+1) if j!=pivot]
        restricted = []
        for old in rows[:t]:
            b = direction*old[pivot]
            restriction = tuple(denom*old[j]-b*row[j] for j in indices)
            if not any(restriction[1:]):
                if restriction[0]<0:
                    return None
            else:
                restricted.append(primitive(restriction))
        part = feasible(restricted,dim-1)
        if part is None:
            return None
        coord = -direction*sum(row[j]*z for j,z in zip(indices,part))
        lifted = [denom*z for z in part]
        lifted.insert(pivot,coord)
        point = primitive(lifted)
    return point


def ceil(q):
    return -((-q.numerator)//q.denominator)


def outward(row):
    return primitive(tuple(ceil(a*10**7) for a in row))


def as_normal(col):
    # Substitute N/k=u+v+S, X/k=u, Y/k=v in a homogeneous normalized seam row.
    n,x,y,k,q = col
    return tuple(enclosure(v)[1] for v in (k,add(n,x),add(n,y),n)),q


BASE_NORMALS = [as_normal(col)[0] for col in SEAM_ROWS]
BASE_ROWS = [outward(row) for row in BASE_NORMALS[:8]]
RHO_HI = tuple(enclosure(v)[1] for v in (add(BWT,D),add(FIELD_ONE,D),add(FIELD_ONE,EWT),FIELD_ONE))
RATIO_COEF = tuple(enclosure(v)[0] for v in COEF)


def suffix_observables(w):
    """One representative per color, listed in chronological order."""
    A=B=0
    for v in reversed(w):
        if v==0:
            break
        A+=1
    for v in reversed(w):
        if v==1:
            break
        B+=1
    K=min(A,B)
    _,d,e,b,_ = RATIO_COEF
    L=(1+A)*(1+B)+1+K+d*(1+B)+e*(1+A)+b+d
    depth = [len(w)-1-w.index(v) if v in w else 10 for v in range(3)]
    def comp(i,j):
        return L if j in w and depth[i]>depth[j] else 0
    return (A,B,A*B+K,B*K-K*(K-1)//2,max(0,A-depth[1])*(1+B+e),
            comp(0,1),comp(2,1),comp(1,0))


def flag_coefficients():
    mat = [[0]*8 for _ in range(8)]
    for size in (1,2,3):
        for w in permutations(range(3),size):
            delta = [a-b for a,b in zip(suffix_observables(w),suffix_observables(w[1:]))]
            p1_check(min(delta)>=0,"nonnegative flag increments")
            mask = sum(1<<v for v in w)
            mat[mask] = [a+b for a,b in zip(mat[mask],delta)]
    return tuple(zip(*mat))


FLAG_COEFF = flag_coefficients()


def flag_bounds(a,h,p):
    monomials=(1,a,h,a*h,p,a*p,h*p,a*h*p)
    return [dot(row,monomials) for row in FLAG_COEFF]


def rows_for_box(al,ah,hl,hh, single_x, omitted=0):
    pl=max(0,1-ah-hh-omitted)
    ph=min(1,1-al-hl)
    if pl>ph:
        return None, None
    A,B,S,Q0,Xbef,YafterX,YafterZ,YbefX=flag_bounds(al,hl,pl)
    cap = BASE_NORMALS[8]
    rows=[
        (0,1,0,0),(0,0,1,0),(0,0,0,1),
        (-1-B,1,0,0),(-1-A,0,1,0),(-S,0,0,1),
        (1,-hl,0,0),(1,0,-al,0),
        (0,ph,ph,ph-1),
        (cap[0]-3*Q0,*cap[1:]),
        (cap[0]+3,cap[1]-3*(1-ah),*cap[2:]),
        (RHO_HI[0]-3*Xbef,*RHO_HI[1:])]
    if single_x:
        rows.append((RHO_HI[0]-3*YbefX,*RHO_HI[1:]))
    return BASE_ROWS+[outward(r) for r in rows], (YafterX,YafterZ)


def bisect_proof(task, single_x, threshold=None, omitted=0):
    # Bounds for a,h as dyadic endpoints. The tau bound is not needed.
    boxes = [(Q(0),Q(1),Q(0),Q(1))]
    count=0
    while boxes:
        al,ah,hl,hh=boxes.pop()
        if al+hl>1:
            continue
        if task=='hmin' and hl>=threshold or task=='hmax' and hh<=threshold:
            continue
        rows,goals=rows_for_box(al,ah,hl,hh,single_x,omitted)
        if rows is None:
            continue
        if task in ('x','z'):
            g=goals[int(task=='z')]
            row=tuple(threshold*c-(g if i==0 else 0) for i,c in enumerate(RHO_HI))
            rows.append(outward(row))
        count+=1
        if feasible(rows,3) is None:
            continue
        p1_check(max(ah-al,hh-hl)>Q(1,2**17),"unproved box: "+str((task,al,ah,hl,hh)))
        if ah-al>=hh-hl:
            mid=(al+ah)/2
            boxes.extend([(al,mid,hl,hh),(mid,ah,hl,hh)])
        else:
            mid=(hl+hh)/2
            boxes.extend([(al,ah,hl,mid),(al,ah,mid,hh)])
    return count


def narrow_witness(kind,gap):
    if kind=='uz' and gap==4:
        return 1
    if kind=='uzx' and gap in (4,5,6,8,10):
        return gap//2-1
    return gap//2


def family_certificates():
    original_pair()
    # The 45 possible short variations all have a failed seam.
    for m in range(4,9):
        for j in range(1,m-2):
            for kind in ('max','uz','uzx'):
                _,ss=profile_and_seam(family(m,j,kind),m-2,m-1)
                p1_check(not passes_seam(ss),"small partial-width variation")
    # All small j and four consecutive recurrence seeds for each fixed right end.
    counts = [0,0]
    for kind in ('max','uz','uzx'):
        for gap in range(3,49):
            for j in range(max(1,9-gap),12):
                m=j+gap
                x,y,z=m-2,m-1,m-3
                pred=family(m,j,kind)
                if gap==3 and kind!='max':
                    _,values=profile_and_seam(pred,x,y)
                    p1_check(sign(combine(values,SEAM_ROWS[-1]))<0,"narrow marked inversion")
                    counter=Extensions(pred)
                    hz=counter.full^((1<<x)|(1<<y)|(1<<z))
                    p1_check(25*counter.count(hz^(1<<m))>12*counter.count(hz),
                          "narrow terminal ratio")
                    counts[1]+=1
                else:
                    v=j+narrow_witness(kind,gap)-1
                    n,d=pair_result(pred,x,y,features(pred,x,y),m,v)
                    p1_check(sign(add(scale(3,n),scale(-1,d)))>0 and
                          sign(add(scale(2,d),scale(-3,n)))>0,"sweep witness")
                    counts[0]+=1
    p1_check(3*(49-9)>2*(49+3) and 3*(49+8)<4*(49-6),"wide midpoint bounds")
    def mm(a,b):
        return tuple(tuple(dot(row,col) for col in zip(*b)) for row in a)
    I=tuple(tuple(int(i==j) for j in range(4)) for i in range(4))
    powers=[I]
    for _ in range(4):
        powers.append(mm(powers[-1],P1_TRANSFER))
    p1_check(all(powers[4][i][j]==sum(c*p[i][j] for c,p in zip((1,3,1,1),powers))
              for i in range(4) for j in range(4)),"positive transfer recurrence")
    return tuple(counts)


def root_obstruction():
    """Exact robustness of the five old top letters under the added x-private letter."""
    m0=65536
    p1_check(3*(m0-8)>2*(m0+1)*(1+HIGH_ROOT),"favored first in the long perturbations")
    # Bound the effect of changing each ordinary terminal probability.
    for row in SEAM_ROWS:
        norm=sum(max(abs(v) for v in enclosure(p)) for p in row[1:])
        p1_check(norm*Q(9,m0+1)<Q(1,250),"seam perturbation radius")
    for m in range(40,44):
        pred=family(m,1,'max')[:-1]
        x,y=m-2,m-1
        full,values=profile_and_seam(pred,x,y)
        for row in SEAM_ROWS:
            p1_check(sign(add(scale(250,combine(values,row)),scale(-full[0],FIELD_ONE)))>0,
                  "old cap seam seeds")
        for i,j in combinations(range(m-5,m),2):
            n,d=pair_result(pred,x,y,full,j,i)
            p1_check(sign(add(scale(333,d),scale(-1000,n)))>0,"old terminal inversion seeds")
        # The old width-three H ends at its middle maximum with probability below 31/100.
        H=Extensions(pred[:m-2])
        p1_check(100*H.suffix((m-4,))<31*H.count(H.full),"old y-private last mass")
    p1_check(3*333*(m0+1)<1000*(m0-8) and 3*7<m0-8,"six-letter perturbation")
    p1_check(Q(31,100)+Q(7,m0-1)<Q(8,25),"private mass after adding the wandering letter")
    p1_check(Q(m0-9,2*(m0+5))>Q(499,1000) and Q(m0+2,2*(m0-8))<Q(501,1000),
          "extra fourth maximum interior pair")


def sweep_table():
    result=[]
    for m in (12,24,40):
        for kind in ('uz','uzx'):
            stats=[0,0,0]
            ends=[]
            for j in range(1,m-2):
                x,y,z=m-2,m-1,m-3
                pred=family(m,j,kind)
                full,ss=profile_and_seam(pred,x,y)
                stats[0]+=passes_seam(ss)
                counter=Extensions(pred)
                hmask=counter.full^((1<<x)|(1<<y))
                gz=hmask^(1<<z)
                ratio=Q(counter.count(gz^(1<<m)),counter.count(gz))
                h=Q(counter.count(gz^(1<<m)),counter.count(hmask))
                ends.append((ratio,h))
                if j<m-3:
                    offset=narrow_witness(kind,m-j)
                    test=pair_result(pred,x,y,full,m,j+offset-1)
                    p1_check(balanced(*test),"medium family comparison")
                    stats[1]+=1
                else:
                    stats[2]+=int(any(balanced(*pair_result(pred,x,y,full,m,v))
                                      for v in range(m)))
            p1_check(ends==sorted(ends) and all(h<=k for (_,h),(_,k) in zip(ends,ends[1:])),
                  "ordered endpoint trade")
            p1_check(stats==[0,m-4,0],"small sweep counts")
            result.append((m,kind,ends[0],ends[-1]))
    expected={
        12:(Q(49,851),Q(8,17),Q(392,677)),
        24:(Q(354421,15439360),Q(4607473,9841862),Q(4607473,7990036)),
        40:(Q(1228979244334,96470474286605),Q(1228979244334,2625176940649),
            Q(1228979244334,2131228233159))}
    for m,kind,first,last in result:
        p1_check((first[1],last[1],last[0])==expected[m],"reported sweep endpoints")
    return result


def four_chain_data(lengths, cap_x, cap_y):
    """Reverse shuffle of four chains. The stopped prefix suffices for all marked weights."""
    # Use a common separated factorial denominator for the finite prefix distribution.
    total=sum(lengths)
    depth=max(sum(cap_x),sum(cap_y))+1
    factors=[1]
    for j in range(depth):
        factors.append(factors[-1]*(total-j))
    normalization=factors[-1]
    # Probability of a race of two as yet unseen colors is L_j/(L_i+L_j).
    for i,j in combinations(range(4),2):
        r=lengths[i]+lengths[j]
        normalization*=r
    sums=[0]*5
    nums=[[0]*5 for _ in range(14)]
    prefix=[0]*4
    first=[depth+1]*4

    def visit(rank,ways,A,B):
        if A>=0 and B>=0:
            w=ways*(normalization//factors[rank])
            K=min(A,B)
            data=((1+A)*(1+B)+1+K,1+B,1+A,1,1)
            for i,v in enumerate((data[0],1+B,1+A,1,B*K-K*(K-1)//2)):
                sums[i]+=w*v
            for j,(a,b) in enumerate(combinations(range(4),2)):
                if first[a]!=first[b]:
                    win=w*int(first[a]>first[b])
                else:
                    win=(w//(lengths[a]+lengths[b]))*lengths[b]
                for k,v in enumerate(data):
                    nums[j][k]+=win*v
            for i,t in enumerate(first):
                cx=max(0,A-t)
                cy=max(0,B-t)
                both=max(0,K-t)
                for j,values in ((6+2*i,(cx*(1+B)+both,0,cx,0,0)),
                                 (7+2*i,(cy*(1+A)+both,cy,0,0,0))):
                    for k,v in enumerate(values):
                        nums[j][k]+=w*v
            return
        for i,n in enumerate(lengths):
            left=n-prefix[i]
            if left<=0:
                continue
            old=first[i]
            if not prefix[i]:
                first[i]=rank
            prefix[i]+=1
            visit(rank+1,ways*left,rank if A<0 and prefix[i]>cap_x[i] else A,
                  rank if B<0 and prefix[i]>cap_y[i] else B)
            prefix[i]-=1
            first[i]=old

    visit(0,1,-1,-1)
    p1_check(sums[3]==normalization,"stopped prefix masses")
    den=combine((*sums[:4],sums[3]),COEF)
    return tuple(sums),den,[combine(n,COEF) for n in nums]


def decimal_bin(num,den,scale0):
    # Monotone integer bisection for floor(scale0 * num / den).
    a,b=0,scale0+1
    while b-a>1:
        m=(a+b)//2
        if sign(add(scale(scale0,num),scale(-m,den)))>=0:
            a=m
        else:
            b=m
    return a


def detailed_flags():
    # Output per last color: A, B, AB+K, Q, three y-before-other numerators,
    # and four x-before-color numerators. One case per specified ordered suffix.
    mat=[[[0]*16 for _ in range(11)] for _ in range(4)]
    def obs(w):
        A=B=0
        for i in reversed(w):
            if i==0:
                break
            A+=1
        for i in reversed(w):
            if i==1:
                break
            B+=1
        K=min(A,B)
        _,d,e,b,_=RATIO_COEF
        L=(1+A)*(1+B)+1+K+d*(1+B)+e*(1+A)+b+d
        ds=[len(w)-1-w.index(i) if i in w else 10 for i in range(4)]
        return [A,B,A*B+K,B*K-K*(K-1)//2]+[
            L*int(i in w and ds[1]>ds[i]) for i in (0,2,3)]+[
            max(0,A-v)*(1+B+e)+max(0,K-v) for v in ds]
    for length in (1,2,3,4):
        for w in permutations(range(4),length):
            mask=sum(1<<i for i in w)
            diff=[a-b for a,b in zip(obs(w),obs(w[1:]))]
            p1_check(min(diff)>=0,"four-color flag increments")
            if w[-1] in (2,3):
                p1_check(diff[2]>=diff[0]+diff[1] and diff[3]>=diff[1],
                      "joint excess flag increments")
            for j,diff0 in enumerate(diff):
                mat[w[-1]][j][mask]+=diff0
    return mat


DETAILED=detailed_flags()
# Work on nonnegative coordinates (u,v,S,Q,A_1,A_2,B_1,B_2,S_1,S_2,1).
UNIT=tuple(tuple(int(i==j) for i in range(11)) for j in range(11))


def vmul(s,row):
    return [s*a for a in row]


def vadd(*rows):
    return [sum(col) for col in zip(*rows)]


def detailed_rows(pl,ph):
    u,v,S,q,A1,A2,B1,B2,S1,S2,c=UNIT
    zero=vmul(0,c)
    # Every sign used in the suffix bounds has already been checked in detailed_flags.
    mono=[1]
    for z in pl:
        mono.extend([z*t for t in mono])
    f=[[dot(mono,row) for row in by_last] for by_last in DETAILED]
    a,h,p1,p2=pl
    _,d,e,b,_=RATIO_COEF
    L0=2+2*d+e+b
    N=vadd(u,v,S)
    A=[zero,vadd(v,vmul(-1,c),vmul(-1,A1),vmul(-1,A2)),A1,A2]
    B=[vadd(u,vmul(-1,c),vmul(-1,B1),vmul(-1,B2)),zero,B1,B2]
    sz=[zero,zero,S1,S2]
    rho=vadd(*(vmul(k,r) for k,r in zip(RHO_HI,(c,u,v,S))))
    rows=[vadd(*(vmul(k,r) for k,r in zip(line,(c,u,v,S))),vmul(-3 if i==8 else 0,q))
          for i,line in enumerate(BASE_NORMALS)]
    rows.extend([vadd(S,vmul(-1,S1),vmul(-1,S2)),vadd(S1,S2,vmul(-1,S)),
                 vadd(c,vmul(-a,v)),vadd(c,vmul(-h,u)),vadd(vmul(ph[2],N),vmul(-1,S1)),
                 vadd(vmul(ph[3],N),vmul(-1,S2)),
                 vadd(q,vmul(ph[0]-1,u),vmul(1-2*p1*p2,c))])
    for i in range(4):
        rows.extend([vadd(A[i],vmul(-f[i][0],c)),vadd(B[i],vmul(-f[i][1],c)),
                     vadd(sz[i],vmul(-f[i][2],c)),vadd(vmul(ph[i],v),vmul(-1,A[i])),
                     vadd(vmul(ph[i],u),vmul(-1,B[i])),
                     (vadd(sz[i],vmul(-1,A[i]),vmul(-1,B[i]),
                           vmul(f[i][0]+f[i][1]-f[i][2],c)) if i>=2 else c)])
    # Earlier maxima 3,2,0 all precede 1 in majority. Their mutual order is immaterial.
    for j,obs in ((3,6),(2,5),(0,4)):
        extra=sum(f[i][obs] for i in range(4) if i!=j)
        rows.append(vadd(vmul(Q(1,3),rho),vmul(-L0*pl[j]-extra,c),
                         vmul(-1-e,A[j]),vmul(-1-d,B[j]),vmul(-1,sz[j])))
    for i in (1,2,3):
        extra=sum(f[j][7+i] for j in range(4) if j!=i)
        rows.append(vadd(vmul(Q(1,3),rho),vmul(-extra,c),vmul(-1-e,A[i]),vmul(-1,sz[i])))
    rows.extend([vadd(q,vmul(-sum(k[3] for k in f),c)),
                 vadd(q,vmul(-1,B1),vmul(-1,B2),
                      vmul(f[2][1]+f[3][1]-f[2][3]-f[3][3],c))])
    return rows


DUAL = (
    ((1, 7787504), (3, 6316588), (10, 9739759), (12, 7009770), (14, 9739759), (20, 14200613), (28, 21265635), (38, 14200613), (41, 9739759)),
    ((1, 5124749), (3, 24907215), (12, 20529519), (22, 16479506), (28, 16479506), (34, 16479506)),
    ((1, 13860484), (8, 1233130), (10, 18627889), (12, 25323329), (13, 18627889), (14, 18627889), (15, 3699389)),
    ((1, 12628912), (10, 15966882), (12, 32464152), (13, 15966882), (14, 15966882), (22, 2335430), (28, 2335430), (34, 2335430)),
    ((1, 12580889), (10, 16160938), (12, 32720961), (13, 16160938), (14, 16160938), (22, 2071778), (28, 2071778), (34, 2071778)),
    ((1, 7648512), (3, 6537104), (10, 9652782), (12, 7632704), (14, 9652782), (20, 14073801), (28, 21075731), (38, 14073801), (41, 9652782)),
    ((1, 7492785), (3, 6839211), (10, 9569678), (12, 8159414), (14, 9569678), (20, 13952635), (28, 20894284), (38, 13952635), (41, 9569678)),
    ((1, 7370925), (3, 7064980), (10, 9501875), (12, 8604673), (14, 9501875), (20, 13853777), (28, 20746243), (38, 13853777), (41, 9501875)),
    ((1, 12576089), (10, 16180337), (12, 32746632), (13, 16180337), (14, 16180337), (22, 2045423), (28, 2045423), (34, 2045423)),
    ((1, 7350951), (3, 7102587), (10, 9490919), (12, 8675780), (14, 9490919), (20, 13837803), (28, 20722321), (38, 13837803), (41, 9490919)),
    ((3, 39748529), (8, 3430381), (10, 2446136), (13, 2446136), (14, 2446136), (17, 19060299), (42, 20131241), (47, 10291143)),
    ((3, 28313111), (4, 3614711), (8, 3595465), (28, 20779739), (29, 13876145), (30, 9517216), (41, 9517216), (46, 10786396)),
    ((3, 28136487), (4, 3592161), (8, 6725651), (17, 13789582), (29, 13789582), (35, 13789582), (46, 20176953)),
    ((3, 1932594), (5, 21306609), (8, 1131784), (10, 7921438), (14, 7921438), (25, 17295543), (29, 11549494), (37, 17295543), (41, 7921438), (42, 2328767), (47, 3395353)),
    ((1, 12574425), (10, 16187062), (12, 32755529), (13, 16187062), (14, 16187062), (22, 2036286), (28, 2036286), (34, 2036286)),
    ((1, 12573095), (10, 16192439), (12, 32762645), (13, 16192439), (14, 16192439), (22, 2028981), (28, 2028981), (34, 2028981)),
    ((1, 12572031), (10, 16196738), (12, 32768334), (13, 16196738), (14, 16196738), (22, 2023141), (28, 2023141), (34, 2023141)),
    ((1, 12571180), (10, 16200174), (12, 32772881), (13, 16200174), (14, 16200174), (22, 2018472), (28, 2018472), (34, 2018472)),
    ((1, 12570501), (10, 16202921), (12, 32776516), (13, 16202921), (14, 16202921), (22, 2014740), (28, 2014740), (34, 2014740)),
    ((1, 12569958), (10, 16205115), (12, 32779420), (13, 16205115), (14, 16205115), (22, 2011759), (28, 2011759), (34, 2011759)),
    ((1, 12569524), (10, 16206870), (12, 32781742), (13, 16206870), (14, 16206870), (22, 2009375), (28, 2009375), (34, 2009375)),
    ((1, 11557356), (10, 15531471), (12, 26103830), (13, 12443966), (14, 15531471), (20, 4501596), (28, 6741209), (38, 4501596), (41, 3087505)),
)


def dual_polynomials():
    # Mobius interpolation of the multi-affine rows. The rows at nonsimplex
    # corners serve only as polynomial evaluations, never as probability claims.
    grid=[]
    for m in range(16):
        p=tuple((m>>j)&1 for j in range(4))
        grid.append(detailed_rows(p,p))
    for j in range(4):
        for m in range(16):
            if m & (1<<j):
                grid[m]=[[v-w for v,w in zip(r,s)] for r,s in zip(grid[m],grid[m^(1<<j)])]
    coeff=[]
    for cert in DUAL:
        p1_check(all(w>=0 for _,w in cert),"nonnegative dual")
        terms={}
        for m in range(16):
            exps=tuple((m>>j)&1 for j in (0,1,3))
            new=[(exps,1)]
            if m&4:
                new.extend((tuple(e+int(i==j) for i,e in enumerate(exps)),-1)
                           for j in range(3))
            vec=[sum(w*grid[m][i][j] for i,w in cert) for j in range(11)]
            for ex,sgn in new:
                if ex not in terms:
                    terms[ex]=[0]*11
                for j in range(11):
                    terms[ex][j]+=sgn*vec[j]
        # Round upper coefficientwise: all three independent masses and primal
        # variables are nonnegative. Dual weights have common scale 10^8.
        coeff.append(tuple(tuple((ex,ceil(r[j])) for ex,r in terms.items() if r[j])
                           for j in range(11)))
    return coeff


def mass_strips():
    polys=dual_polynomials()
    G=100*2**16
    exps=sorted({ex for cert in polys for r in cert for ex,c in r})
    indices={ex:i for i,ex in enumerate(exps)}
    certs=[tuple(tuple((indices[ex],c) for ex,c in r) for r in cert) for cert in polys]
    Gpow=[G**(4-sum(ex)) for ex in exps]
    # Bound every nonnegative primal coordinate by 8 using just the seam.
    for i in range(3):
        r=[-8,0,0,0]
        r[1+i]=1
        p1_check(feasible(BASE_ROWS+[outward(BASE_NORMALS[-1]),(0,1,0,0),(0,0,1,0),
                                  (0,0,0,1),r],3) is None,"normalized seam coordinate bound")
    # Q <= S, and each residual moment is bounded by its total.
    answer=[]
    for lo,hi in ((42,43),(67,69)):
        stack=[((0,lo*G//100,0),(G,hi*G//100,G//2))]
        tested=0
        while stack:
            l,r=stack.pop()
            if l[0]+l[1]+2*l[2]>G:
                continue
            tested+=1
            r=tuple(min(right,(G-l[0]-l[1])//2+1 if i==2
                        else G-l[1-i]-2*l[2]) for i,right in enumerate(r))
            if any(b<a for a,b in zip(l,r)):
                continue
            lp=[[1,z,z*z] for z in l]
            hp=[[1,z,z*z] for z in r]
            lower=[n*lp[0][i]*lp[1][j]*lp[2][k] for (i,j,k),n in zip(exps,Gpow)]
            upper=[n*hp[0][i]*hp[1][j]*hp[2][k] for (i,j,k),n in zip(exps,Gpow)]
            def excludes(cert):
                vals=[sum(v*(upper[i] if v>0 else lower[i]) for i,v in row) for row in cert]
                return vals[-1]+8*sum(max(0,x) for x in vals[:-1])<0
            if any(excludes(c) for c in certs):
                continue
            b=max(range(3),key=lambda i:r[i]-l[i])
            mid=(l[b]+r[b])//2
            p1_check(l[b]<mid<r[b],"uncovered mass point "+str((l,r)))
            r1=list(r)
            r1[b]=mid
            l1=list(l)
            l1[b]=mid
            stack.extend(((l,tuple(r1)),(tuple(l1),r)))
        answer.append(tested)
    return tuple(answer)


def a_flags():
    def obs(w):
        A=B=0
        for i in reversed(w):
            if i==0:
                break
            A+=1
        for i in reversed(w):
            if i<2:
                break
            B+=1
        K=min(A,B)
        _,d,e,b,_=RATIO_COEF
        L=(1+A)*(1+B)+1+K+d*(1+B)+e*(1+A)+b+d
        ds=[len(w)-1-w.index(v) if v in w else 10 for v in range(4)]
        return (A,B,A*B+K,B*K-K*(K-1)//2-B,L*int(2 in w and ds[3]>ds[2]),
                *(max(A-ds[j],0)*(1+B+e)+max(K-ds[j],0) for j in (1,2,3)))
    coeff=[[0]*16 for _ in range(8)]
    for length in (1,2,3,4):
        for w in permutations(range(4),length):
            diff=[a-b for a,b in zip(obs(w),obs(w[1:]))]
            p1_check(min(diff)>=0,"1A flag increments")
            for j,val in enumerate(diff):
                coeff[j][sum(1<<i for i in w)]+=val
    return coeff


AFLAGS=a_flags()


def a_regime(floor_e,floor_l):
    unit=100*2**13
    stack=[((0,int(floor_e*unit),int(floor_l*unit)),(unit,unit,unit))]
    count=0
    while stack:
        lo,hi=stack.pop()
        if sum(lo)>unit:
            continue
        hi=tuple(min(r,unit-sum(lo)+l) for l,r in zip(lo,hi))
        al,el,ll=(Q(z,unit) for z in lo)
        ah,eh,lh=(Q(z,unit) for z in hi)
        hl=max(0,1-ah-eh-lh)
        terms=[1]
        for z in (al,hl,el,ll):
            terms.extend([z*c for c in terms])
        A,B,S,Qminus,inv,*mark=[dot(row,terms) for row in AFLAGS]
        last=BASE_NORMALS[-1]
        rows=[(-1-B,1,0,0),(-1-A,0,1,0),(-S,0,0,1),
              (1,0,-al,0),(1,eh+lh-1,0,0),(0,eh+lh,eh+lh,eh+lh-1),
              (last[0]+3-3*Qminus,last[1]-3,*last[2:])]
        rows.extend((RHO_HI[0]-3*g,*RHO_HI[1:]) for g in (inv,*mark))
        count+=1
        if feasible(BASE_ROWS+[outward(r) for r in rows],3) is None:
            continue
        i=max(range(3),key=lambda j:hi[j]-lo[j])
        mid=(hi[i]+lo[i])//2
        p1_check(lo[i]<mid<hi[i],"1A box "+str((lo,hi)))
        l1=list(lo)
        l1[i]=mid
        r1=list(hi)
        r1[i]=mid
        stack.extend(((tuple(l1),hi),(lo,tuple(r1))))
    return count


def small_caps():
    result={}
    # Natural labels on G, fixed labels for every original maximum. Isomorphic
    # presentations are counted with the multiplicity of this parametrization.
    types=((4,(0,),(1,)),(3,(0,),(1,)),(4,(0,3),(1,)),
           (4,(0,),(1,3)),(4,(0,3),(1,3)))
    for M,xs,ys in types:
        total=seams=0
        for b in range(3):
            for base in product(*(range(1<<i) for i in range(b))):
                if close(base)!=base:
                    continue
                full=(1<<b)-1
                ideals=[m for m in range(full+1) if all(not(base[v]&~m) for v in bits(m))]
                for pre in product(ideals,repeat=M):
                    if any(all(not(p&(1<<v)) for p in pre) for v in range(b)):
                        continue
                    H=base+pre
                    w=max(sum(1 for _ in bits(mask))
                          for mask in range(1<<len(H)) if all(not(H[v]&mask) for v in bits(mask)))
                    if w!=4:
                        continue
                    x,y=len(H),len(H)+1
                    left=sum(1<<(b+i) for i in xs)
                    right=sum(1<<(b+i) for i in ys)
                    for s in ideals:
                        if any(pre[i]&~s for i in xs):
                            continue
                        for t in ideals:
                            if any(pre[i]&~t for i in ys):
                                continue
                            total+=1
                            pred=H+(left|s,right|t)
                            _,values=profile_and_seam(pred,x,y)
                            seams+=passes_seam(values)
        result[M,xs,ys]=(total,seams)
    return tuple(result.values())


def finite_chain_fixtures():
    cases=[((590,2570,690,150),(0,1,4,3),(4,0,4,2),
            (8201,6425,2511,3594,1024,1786,0,528,2671,0,2245,1441,608,383)),
           ((280,960,360,2),(0,1,4,1),(1,0,2,1),
            (7938,6825,93,4318,38,55,0,505,2601,0,2674,1673,21,13))]
    for lengths,cx,cy,expect in cases:
        values,den,nums=four_chain_data(lengths,cx,cy)
        p1_check(passes_seam(values),"genuine four-chain seam")
        p1_check(tuple(decimal_bin(n,den,10000) for n in nums)==expect,"four-chain comparisons")
    # Recount a small shuffle directly by ideals with the two marks adjoined.
    lens=(2,3,2,2)
    cx,cy=(0,1,1,1),(1,0,1,1)
    rows=[]
    px=py=0
    tops=[]
    for length,a,b in zip(lens,cx,cy):
        start=len(rows)
        for j in range(length):
            rows.append(((1<<j)-1)<<start)
        px|=((1<<(length-a))-1)<<start
        py|=((1<<(length-b))-1)<<start
        tops.append(len(rows)-1)
    x,y=len(rows),len(rows)+1
    pred=tuple(rows+[px,py])
    full,values=profile_and_seam(pred,x,y)
    sums,den,nums=four_chain_data(lens,cx,cy)
    p1_check(all(a*sums[3]==b*values[3] for a,b in zip(values,sums)),"shuffle count identity")
    pairs=list(combinations(tops,2))+[(j,i) for i in tops for j in (x,y)]
    for (a,b),num in zip(pairs,nums):
        n,d=pair_result(pred,x,y,full,a,b)
        p1_check(mul(n,den)==mul(num,d),"shuffle and ideal DP agree")


def relaxed_point():
    p=tuple(Q(i,100) for i in (23,54,16,7))
    v=tuple(Q(i,1000) for i in (1636,2297,1094,361,276,137,219,108,798,296))+(1,)
    p1_check(all(dot(row,v)>=0 for row in detailed_rows(p,p)),"interior moment relaxation")
    # Also impose the three minority directions among the first three maxima.
    order=(3,0,2)
    u,y,S,q,A1,A2,B1,B2,S1,S2,_=v
    A=(0,y-1-A1-A2,A1,A2)
    B=(u-1-B1-B2,0,B1,B2)
    joint=(0,0,S1,S2)
    _,d,e,b,_=RATIO_COEF
    L0=2+2*d+e+b
    rho=dot(RHO_HI,(1,u,y,S))
    for i,j in combinations(order,2):
        def obs(w):
            if i not in w or j in w and w.index(j)>w.index(i):
                return 0
            nr=br=0
            for v0 in reversed(w):
                if v0==0:
                    break
                nr+=1
            for v0 in reversed(w):
                if v0==1:
                    break
                br+=1
            return L0+(1+e)*nr+(1+d)*br+nr*br+min(nr,br)
        bound=L0*p[i]+(1+e)*A[i]+(1+d)*B[i]+joint[i]
        for ell in range(1,5):
            for w in permutations(range(4),ell):
                if w[-1]==i:
                    continue
                prob=1
                for col in w:
                    prob*=p[col]
                bound+=prob*(obs(w)-obs(w[1:]))
        p1_check(3*bound<rho,"other minority flag bounds at the relaxation point")


def analytic_constants():
    from math import factorial
    def exp_bounds(x,m):
        first=sum(x**i/factorial(i) for i in range(m+1))
        return first,first+x**(m+1)/factorial(m+1)/(1-x/(m+2))
    el,eh=exp_bounds(Q(1),12)
    _,e9=exp_bounds(Q(9,10),12)
    p1_check((1-6/el*(eh/3)**10)*2**31>(10*e9)**6,"six-sign pinning constant")
    p1_check(Q(3186,13186)>Q(6,25) and Q(6,25)*Q(63,80*3)>Q(1,16),
          "penultimate suffix floor")
    p1_check(Q(189,100)/Q(12,5)==Q(63,80) and Q(63,80*15)==Q(21,400),
          "deletion ratios")
    for X,Y,k in ((0,0,0),(1,0,0),(0,1,0),(Q(1,2),Q(1,2),Q(1,2))):
        den=combine((1,X,Y,k,k),COEF)
        p1_check(sign(add(scale(12,FIELD_ONE),scale(-5,den)))>0,"deletion simplex")
    nonnegative=[(0,1,0,0),(0,0,1,0),(0,0,0,1)]
    cap0=BASE_NORMALS[-1]
    region=BASE_ROWS+nonnegative+[outward(cap0)]
    mu_row=(cap0[0]+3,cap0[1]-3,cap0[2],cap0[3])
    unique=region+[outward(mu_row)]
    p1_check(feasible(unique,3) is not None and
          feasible(unique+[outward((Q(13186,10000),-1,0,0))],3) is None and
          feasible(unique+[outward((Q(-37,25),1,0,0))],3) is None,
          "bounds on mean terminal y-incomparables")
    trade=tuple(Q(19,96)*c for c in cap0)
    trade=(trade[0]-Q(13,32)-Q(12,25),trade[1]+Q(13,32),trade[2],trade[3])
    p1_check(feasible(unique+[outward(trade)],3) is None,"quadratic trade on the seam")
    p1_check(Q(12,25)**2/(1+Q(12,25))==Q(144,925),"two-letter tail upper bound")
    for c,which in ((EWT,2),(D,1)):
        lower,upper=enclosure(c)
        row=[-2*(1+lower),0,0,2]
        row[which]=2*(1+upper)
        coeff=list(zip((add(BWT,D),add(FIELD_ONE,D),add(FIELD_ONE,EWT),FIELD_ONE),row))
        slack=tuple(b-enclosure(a)[0] for a,b in coeff)
        p1_check(feasible(region+[outward(slack)],3) is None,"orientation of mark versus H")
    # Independently bound Z > 189/100 in the normalized eight-cut region with Q >= 0.
    rho_lo=tuple(enclosure(c)[0] for c in (add(BWT,D),add(FIELD_ONE,D),add(FIELD_ONE,EWT),FIELD_ONE))
    row=tuple((0 if i==0 else Q(189,100))-k for i,k in enumerate(rho_lo))
    p1_check(feasible(BASE_ROWS+[outward(BASE_NORMALS[-1]),(0,1,0,0),(0,0,1,0),(0,0,0,1),
                              outward(row)],3) is None,"cap denominator bound")


def insertion_checks():
    # Independent word checks of the constant slot law, including a branching I_y.
    for below in (False,True):
        # u=0, another penultimate=1, unmarked z=4, marks x=5,y=6.
        pred=close((0,0,0,0,3,(1 if below else 0)|4,12))
        x,y=5,6
        cap=Extensions(pred)
        H=cap.full^((1<<x)|(1<<y))
        u,z=0,4
        qratio=Q(cap.count(H^(1<<u)^(1<<z)),cap.count(H^(1<<z)))
        pstar=Q(cap.count(cap.full^(1<<u)),cap.count(cap.full))
        p1_check(pstar<=(2+int(below))*Q(4,7)*qratio,"released penultimate deletion")
        def suffix(w):
            return (w[-1:]==(x,),w[-1:]==(y,),w[-2:]==(x,y),w[-2:]==(y,x))
        for w in permutations(range(7)):
            rank={v:i for i,v in enumerate(w)}
            if all(all(rank[a]<rank[v] for a in bits(row)) for v,row in enumerate(pred)):
                p1_check(suffix(w)==suffix(tuple(v for v in w if v!=u)),"insertion weight")
    # End monotonicity need not continue across the penultimate slot.
    c=8
    ranks=[[0]*5 for _ in range(c)]
    for xp,yp in permutations(range(c),2):
        w=list(range(c-2))
        other=iter(w)
        word=tuple(c-2 if i==xp else c-1 if i==yp else next(other) for i in range(c))
        r=word.index(c-3)
        f=(1,word[-1]==c-2,word[-1]==c-1,word[-2:]==(c-2,c-1),word[-2:]==(c-1,c-2))
        ranks[r]=[a+b for a,b in zip(ranks[r],f)]
    poly=[combine(r,COEF) for r in ranks]
    p1_check(all(sign(add(b,scale(-1,a)))>=0 for a,b in zip(poly[:c-3],poly[1:c-2]))
          and sign(add(poly[-2],scale(-1,poly[-3])))>0,"penultimate rank can increase")


def end_moment_fixture():
    # Recover the disjoint last-letter pieces from actual words, independently
    # of the suffix-polynomial interpolation used by the mass-strip proof.
    H=(0,0,1,3,2,0)
    x,y=6,7
    cap=H+(7,11)
    cnt=Extensions(H)
    mass=[Q(cnt.suffix((i,)),cnt.count(cnt.full)) for i in range(2,6)]
    mon=[1]
    for t0 in mass:
        mon.extend([t0*z for z in mon])
    flags=[[dot(row,mon) for row in m] for m in DETAILED]
    totals=[[0]*11 for _ in range(4)]
    _,d,e,b,_=RATIO_COEF
    nh=cnt.count(cnt.full)
    for w in permutations(range(6)):
        if any(any(w.index(i)>w.index(j) for i in bits(mask)) for j,mask in enumerate(H)):
            continue
        last=w[-1]-2
        A=5-max(w.index(i) for i in bits(cap[x]))
        B=5-max(w.index(i) for i in bits(cap[y]))
        K=min(A,B)
        ratio=(1+A)*(1+B)+1+K+d*(1+B)+e*(1+A)+b+d
        q=B*K-K*(K-1)//2
        ds=[5-w.index(j) for j in range(2,6)]
        data=[A,B,A*B+K,q]+[ratio*int(ds[1]>ds[j]) for j in (0,2,3)]+[
            max(A-t0,0)*(1+B+e)+max(K-t0,0) for t0 in ds]
        totals[last]=[a+j for a,j in zip(totals[last],data)]
    _,ss=profile_and_seam(cap,x,y)
    for j,m in enumerate(totals):
        p1_check(all(t>=nh*z for t,z in zip(m,flags[j])),"stratified flag domination")
        p1_check(m[0]<=nh*mass[j]*Q(ss[2],ss[3]) and m[1]<=nh*mass[j]*Q(ss[1],ss[3]),
              "single-run ceilings")
        if j>=2:
            p1_check(m[2]-m[0]-m[1]>=nh*(flags[j][2]-flags[j][0]-flags[j][1])
                  and m[3]-m[1]>=nh*(flags[j][3]-flags[j][1]),"excess domination")
        stored=(2+2*d+e+b)*nh*mass[j]+(1+e)*m[0]+(1+d)*m[1]+m[2]
        if j!=1:
            p1_check(stored==m[{0:4,2:5,3:6}[j]],"last-color comparison term")
        p1_check((1+e)*m[0]+m[2]==m[7+j],"last-color marked inversion term")
    p1_check(sum(m[2] for m in totals)==ss[0]-ss[1]-ss[2] and sum(m[3] for m in totals)==ss[4],
          "direct residual moments")


def run_stage1_checks():
    p1_check(quartic(LOW_ROOT)<0<quartic(HIGH_ROOT),"root bracket")
    original_pair()
    analytic_constants()
    insertion_checks()
    end_moment_fixture()
    results=[bisect_proof(t,False,Q(1,3)) for t in ('x','z')]
    results.extend((bisect_proof('hmin',True,Q(21,50)),bisect_proof('hmax',True,Q(69,100)),
                    bisect_proof('z',True,Q(2,5))))
    extra=[bisect_proof(t,False,Q(1,3),Q(1,20)) for t in ('x','z')]
    strips=mass_strips()
    relaxed_point()
    p1_check(results==[63,59,110,52,167] and extra==[237,187] and strips==(2817,8061),
          "reported boxes")
    print("PASS B terminal flags",tuple(results),tuple(extra),"mass strips",strips)
    print("PASS 1B and three-maxima pure split: 43/100 < h < 67/100")
    print("PASS 1A earlier unmarked maximum has H-last mass below 9/50; boxes",
          a_regime(Q(9,50),Q(0)))
    print("PASS maximal-rank law, released penultimate and strict suffix floor 2^-35")
    print("PASS predecessor sweeps, transfer seeds and direct small starts",family_certificates())
    sweep_table()
    root_obstruction()
    print("PASS both original families and shared-fourth 3B obstruction, m >= 65536")
    sm=small_caps()
    p1_check(sm==((1241,0),(24,0),(837,0),(837,0),(610,0)),"small cap enumeration")
    finite_chain_fixtures()
    print("PASS finite cap enumeration",sm,"and two connected 1B seam fixtures")
    # A structural audit of this very source. All divisions operate on Fraction operands
    # or are explicit integer quotients. No optimization-dependent checks are used.
    print("PASS Part I (sweeps, 2^-35 release floor, small caps, and wandering obstructions)")



# === PART II: 145 Exact Real-Simplex Covers, Closures & Full-Cap Scan ===
import ast
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import factorial
from pathlib import Path


def check(value, message):
    if not value:
        raise ArithmeticError(message)


# A linear expression is a sparse map from a variable name to a coefficient.
# The constant has its own key. All other coordinates are nonnegative.
class Form(dict):
    def __add__(self, other):
        result = Form(self)
        if isinstance(other, int) and other == 0:
            return result
        for k, v in other.items():
            c = result.get(k, 0) + v
            if c:
                result[k] = c
            elif k in result:
                del result[k]
        return result

    __radd__ = __add__

    def __mul__(self, c):
        return Form({k: v*c for k, v in self.items() if v*c})

    __rmul__ = __mul__

    def __sub__(self, other):
        return self + other*(-1)


ONE = Form(unit=1)
Z0 = Form()
TLO = F(4580046149505443, 10**16)
THI = TLO + F(1, 10**16)
TYPES = {'1B': 'XYTT', '3': 'XYT', 'XX': 'XXYT', 'YY': 'XYYT',
         '1A': 'DYTT', 'shared': 'XYDT', '3AD': 'DDYT', '3AY': 'DYYT', '3At': 'DYT'}
TRANSFER = ((1,1,1,0), (1,0,0,1), (0,1,0,1), (1,0,0,0))


def coeffs(t):
    b = t+t*t
    g = 2*t*t+t**3
    return t, b+g, b, g


def round_up(q):
    return F(-((-q*10**8)//1), 10**8)


def seam_rows():
    """Nine coefficientwise outer slacks on (1, E A, E B, S, Q)."""
    d, e, b, g = coeffs(TLO)
    D, E, B, _ = coeffs(THI)
    A, U, S, Q = (Form({v: 1}) for v in ('A','B','S','Q'))
    x, y = ONE+U, ONE+A
    n = x+y+S
    f = (n, y+ONE, y, x+ONE)
    rho = n + D*x + E*y + (B+D)*ONE
    inv = [(x+ONE)*d+ONE*b, (y+ONE)*b+y*d*d+ONE*d,
           (y+ONE)*d*d+y*g, f[0]*(d*b+d**3)+f[2]*g]
    w = [d**3*v for v in (3+3*d,1+2*d,0,1+2*d)]
    for _ in range(4):
        inv.append(sum(a*z for a,z in zip(f,w)))
        w = [d*sum(a*z for a,z in zip(row,w)) for row in TRANSFER]
    inv.append(Q+(1+d)*x+d*ONE)
    return [Form({k: round_up(z) for k,z in (rho-3*i).items()}) for i in inv]


SEAM = seam_rows()


def indices(mask, size):
    return (i for i in range(size) if mask & (1 << i))


class SuffixModel:
    """Linear counting identities for all subsets of the original maxima."""
    def __init__(self, family, modes=(), order=()):
        self.order = tuple(order)
        self.modes = dict(modes)
        self.colors = TYPES[family]
        self.size = n = len(self.colors)
        self.all = (1 << n)-1
        self.ax = sum(1<<i for i,c in enumerate(self.colors) if c in 'YT')
        self.by = sum(1<<i for i,c in enumerate(self.colors) if c in 'XT')
        self.both = self.ax & self.by
        self.pool = {}
        self.mass = {}
        self.variables = set()
        self.static = []
        self.changing = []
        self.rho = None
        self.events_static, self.events_changing = {}, {}

        def atom(name, t):
            if t == 0:
                return Z0
            key = (name,t)
            self.variables.add(key)
            return Form({key:1})

        for t in reversed(range(1<<n)):
            rest = [1<<j for j in indices(self.all^t,n)]
            m = atom('m',t)
            self.mass[t] = m
            self.pool['p',t] = m + sum(self.get('p',t+i) for i in rest)
            for o, active in (('A',self.ax),('B',self.by),('K',self.both),
                              ('R',self.both),('Q',self.both)):
                if t & ~active:
                    continue
                z = atom(o,t)
                for i in rest:
                    if active&i:
                        u = t+i
                        z += self.get('p',u) + self.get(o,u)
                        if o in ('R','Q'):
                            z += self.get('A' if o=='R' else 'B',u)
                self.pool[o,t] = z
        r = self.get('p',0)
        self.static.extend([r-ONE, ONE-r])
        a,b,q,s = (self.get(i,0) for i in ('A','B','Q','R'))
        s += q
        subs = {'unit': ONE, 'A':a, 'B':b, 'S':s, 'Q':q}
        for row in SEAM:
            self.static.append(sum(v*subs[k] for k,v in row.items()))
        d,e,bt,_ = coeffs(THI)
        self.rho = round_up(2+2*d+e+bt)*ONE + round_up(1+e)*a + round_up(1+d)*b+s
        self.v, self.u = ONE+a, ONE+b
        self.N = self.v+self.u+s
        self.lower_d, self.lower_e, self.lower_b, _ = [F((x*10**8)//1,10**8) for x in coeffs(TLO)]
        self.comps, self.marks = {}, {}
        self.missed = {}
        self.late_marks = {}
        self.races = {}
        self.reverse_races()
        self.cylinder_rows()
        self.basic_bounds()
        self.second_layer()
        self.conditional_bounds()
        self.layered_races()
        self.private_pivot()
        self.penultimate()

    def get(self,name,t):
        return self.pool.get((name,t),Z0)

    def residual(self,name,t):
        return Form({(name,t):1}) if (name,t) in self.variables else Z0

    def reverse_races(self):
        for early,late in combinations(self.order,2):
            ie,jl = 1<<early,1<<late
            for t in reversed(range(self.all+1)):
                if t & (ie|jl):
                    continue
                key = ('race%d%d' % (early,late),t)
                new = Z0
                if t:
                    self.variables.add(key)
                    new = Form({key:1})
                    self.static.append(self.mass[t]-new)
                    rem=self.all^(t|ie|jl)
                    self.add_scaled(new,[(('race',early,rem),-1,self.mass[t])])
                total = new+self.get('p',t|ie)+sum(self.races[early,late,t|(1<<k)][0]
                            for k in indices(self.all^(t|ie|jl),self.size))
                self.races[early,late,t] = (total,new)
                for d in (2,4,7,12,20):
                    pos,neg=('survive',early,d),('rankcap',early,d)
                    self.add_scaled(total,[(pos,-1,self.get('p',t)),(neg,1,self.get('p',t|jl))])
                    if t:
                        self.add_scaled(new,[(pos,-1,self.mass[t]),(neg,1,self.mass[t|jl]),
                                              (('private_rankcap',early,d,t),-1,self.mass[jl])])

    def cylinder_rows(self):
        n = self.size
        self.comps = {(j,i):Z0 for i in range(n) for j in range(n) if j!=i}
        self.marks = {(mark,i):Z0 for i in range(n) for mark in 'xy'}
        d,e,b = self.lower_d,self.lower_e,self.lower_b
        for k in range(1,n+1):
            for w in permutations(range(n),k):
                # w starts with the last letter and ends with the pivot i.
                i = w[-1]
                t = sum(1<<j for j in w)
                na = next((j for j,v in enumerate(w) if not self.ax & (1<<v)),k)
                nb = next((j for j,v in enumerate(w) if not self.by & (1<<v)),k)
                p = self.get('p',t)
                A, B = self.get('A',t), self.get('B',t)
                S = self.get('R',t)+self.get('Q',t)
                # On this cylinder A=na+A_remaining if na=k, else na;
                # the analogous formula holds for B. The product plus the
                # minimum contains the residual S exactly when both continue.
                az,bz = na*p+A, nb*p+B
                sz = (na*nb+min(na,nb))*p + nb*A + na*B + S
                weight = (2+2*d+e+b)*p + (1+e)*az + (1+d)*bz + sz
                for j in indices(self.all^t,n):
                    self.comps[j,i] += weight
                    for other in indices((self.all^t)^(1<<j),n):
                        pair = (other,j)
                        terms = self.missed.setdefault(pair,[])
                        floor = (2+2*d+e+b)+(1+e)*na+(1+d)*nb+na*nb+min(na,nb)
                        if (j,other,t) in self.races:
                            self.comps[pair] += floor*self.races[j,other,t][1]
                        else:
                            terms.append((('race',j,self.all^(t|(1<<j)|(1<<other))),-3,
                                          floor*self.mass[t]))
                        for o,mult in (('A',1+e+nb),('B',1+d+na)):
                            terms.append((('marked_race',o,j),-3,mult*self.residual(o,t)))
                    for o,mark,mult in (('A','x',1+e+nb),('B','y',1+d+na)):
                        active = self.ax if o=='A' else self.by
                        if not t & ~active and active & (1<<j):
                            self.late_marks.setdefault((mark,j),[]).append(
                                (('one_mark',o,j),-3,mult*self.residual(o,t)))
                if na==k:
                    self.marks['x',i] += (1+nb+e+int(nb==k))*p + (1+nb+e)*A + B + S
                if nb==k:
                    self.marks['y',i] += (1+na+d+int(na==k))*p + (1+na+d)*B + A + S
        for k,v in self.marks.items():
            if v:
                self.events_changing[len(self.changing)]=k
                self.add_scaled(self.rho-3*v,self.late_marks.get(k,[]))

    def add_scaled(self, base, terms):
        """base plus sum(coefficient * positive form), with named interval coefficients."""
        self.changing.append((base,terms))

    def basic_bounds(self):
        g = self.get
        n=self.size
        for t in range(1,1<<n):
            p = g('p',t)
            for j in indices(self.all^t,n):
                self.add_scaled(g('p',t+(1<<j)),[(('lo',j),-1,p)])
            # After t active deletions the mean remaining run can only decrease.
            for o,active,v in (('A',self.ax,self.v),('B',self.by,self.u)):
                if t & ~active:
                    continue
                self.add_scaled(-1*g(o,t),[(('hi_run',o),1,p)])
                self.add_scaled(-1*self.residual(o,t),
                                [(('hi_slot',o),1,self.mass[t])])
            if t & ~self.both:
                continue
            for q, o, inactive in (('R','A','Y'),('Q','B','X')):
                run = g(o,t)
                k = g('K',t)
                self.add_scaled(run-k,[(("group_lo",inactive),-1,p+k)])
                # On every additional common-run letter, plus every original
                # private maximum active in o that survives the whole suffix.
                self.add_scaled(g(q,t)-k,[(('group_lo',inactive),-1,k)])
                self.add_scaled(-1*g(q,t),[(('hi_slot',o),1,k)])
                self.static.append(self.residual(q,t)-self.residual('K',t))
                self.add_scaled(self.residual(o,t)-self.residual('K',t),
                                [(('group_lo',inactive),-1,self.residual('K',t))])
                endpoint = p+run
                self.add_scaled(-1*g(q,t),[(('tail_odds',0),1,endpoint)])
                self.add_scaled(-1*self.residual(q,t),
                                [(('hi_slot',o),1,self.residual('K',t))])
                self.add_scaled(self.residual(q,t)-self.residual('K',t),
                                [(('group_lo',inactive),-1,self.residual('K',t))])
            self.add_scaled(-1*g('K',t),[(('tail_odds',0),1,p)])
            # Bounds on the leftover run after the common letters.
            for o,private in (('A','Y'),('B','X')):
                self.add_scaled(g(o,t)-g('K',t),[(('group_lo',private),-1,p)])
        for j,c in enumerate(self.colors):
            t=1<<j
            for o,active,v in (('A',self.ax,self.v),('B',self.by,self.u)):
                if t&active:
                    self.add_scaled(-1*(g('p',t)+g(o,t)),[(('hi',j),1,v)])
            if c=='T':
                end = 2*g('p',t)+g('A',t)+g('B',t)+g('R',t)+g('Q',t)
                self.add_scaled(-1*end,[(('hi',j),1,self.N)])
        for o,act,v in (('A',self.ax,self.v),('B',self.by,self.u)):
            self.add_scaled(ONE,[(('inactive',act),-1,v)])

    def second_layer(self):
        # Each maximal vertex first exposed after one original deletion
        # persists when other original maxima are deleted. With four original
        # maxima there is at most one such vertex for each singleton.
        for t in range(1,self.all+1):
            for o,act in (('A',self.ax),('B',self.by)):
                if t & ~act:
                    continue
                terms = [(('hi_slot',o),1,self.mass[t])]
                lower = []
                for i in indices(t,self.size):
                    b = 1<<i
                    mode = self.modes.get(i)
                    if mode is None:
                        continue
                    active = mode in ('YT' if o=='A' else 'XT')
                    if active:
                        lower.append((('product',t^b),-1,self.mass[b]))
                        for j in indices(act & ~t,self.size):
                            lower.append((('product',(t^b)|(1<<j)),-1,self.mass[b]))
                    else:
                        terms.append((('weighted',o,t^b),-1,self.mass[b]))
                if len(terms)>1:
                    self.add_scaled(-1*self.residual(o,t),terms)
                if lower:
                    self.add_scaled(self.residual(o,t),lower)
            for o in ('K',):
                if t & ~self.both:
                    continue
                self.add_scaled(-1*self.residual(o,t),[(('tail_slots',0),1,self.mass[t])])
        # In a common deletion with one true vertex removed, the first
        # remaining true/private/true strings give the two extra ordered triples.
        for i in indices(self.both,self.size):
            t=1<<i
            for o,part in (('A','Y'),('B','X')):
                surplus=self.get(o,t)-self.get('K',t)
                for j,c in enumerate(self.colors):
                    if c==part:
                        surplus-=self.get('p',t|(1<<j))
                        for z in indices(self.both^t,self.size):
                            surplus-=2*self.get('p',t|(1<<j)|(1<<z))
                self.static.append(surplus)

    def conditional_bounds(self):
        self.slopes = [(o,i) for o,act in (('A',self.ax),('B',self.by))
                       for i in indices(act,self.size)]
        for o,i in self.slopes:
            b = 1<<i
            v = self.v if o=='A' else self.u
            active = self.ax if o=='A' else self.by
            self.add_scaled(-1*(self.get('p',b)+self.get(o,b)),
                            [(('slope',o,i),1,self.get('p',b))])
            for t in range(1,self.all+1):
                if t & ~active or not t & b:
                    continue
                self.add_scaled(-1*(self.get('p',t)+self.get(o,t)),
                                [(('slope',o,i),1,self.get('p',t))])
                self.add_scaled(-1*self.residual(o,t),[(('slope',o,i),1,self.mass[t])])
                if not t & ~self.both:
                    q = 'R' if o=='A' else 'Q'
                    self.add_scaled(-1*self.get(q,t),[(('slope',o,i),1,self.get('K',t))])
                    self.add_scaled(-1*self.residual(q,t),[(('slope',o,i),1,self.residual('K',t))])
            for t in range(1,self.all+1):
                if t & ~active or t & b:
                    continue
                self.add_scaled(self.get('p',t|b)+self.get(o,t|b),
                                [(('one_mark',o,i),-1,self.get('p',t)+self.get(o,t))])
        # Counts ending in a true maximum, before and after removing one mark.
        for i in indices(self.both,self.size):
            t=1<<i
            end=2*self.get('p',t)+sum(self.get(z,t) for z in 'ABRQ')
            for o in 'AB':
                self.add_scaled(-1*end,[(('cap_ratio',o),1,self.get('p',t)+self.get(o,t))])
    def layered_races(self):
        # Four ordinary extension laws in the mixture defining W.
        g = self.get
        for i,j in combinations(self.order,2):
            sets = {}
            for t in range(self.all+1):
                if not t & ((1<<i)|(1<<j)):
                    sets['H',t] = self.races[i,j,t][0]
            for name,active in (('A',self.ax),('B',self.by),('C',self.both)):
                for t in reversed(range(self.all+1)):
                    if t & (~active|(1<<i)|(1<<j)):
                        continue
                    one = name!='C'
                    def size(t):
                        if one:
                            return g('p',t)+g(name,t)
                        return 2*g('p',t)+sum(g(o,t) for o in 'ABRQ')
                    def atom(t):
                        if one:
                            return self.residual(name,t)
                        return self.residual('R',t)+self.residual('Q',t)
                    survived = Z0
                    if t:
                        key=('excess%s%d%d' % (name,i,j),t)
                        survived=Form({key:1})
                        self.variables.add(key)
                        self.static.append(atom(t)-survived)
                        if one:
                            self.add_scaled(survived,[(('marked_race',name,i),-1,atom(t))])
                            self.add_scaled(survived-self.races[i,j,t][1]+self.mass[t],
                                            [(('inv_slots',name),-1,atom(t))])
                    total = survived+(sets['H',t] if one else sets['A',t]+sets['B',t])
                    if active & (1<<i):
                        total+=size(t|(1<<i))
                    total+=sum(sets[name,t|(1<<k)] for k in indices(active&~(t|(1<<i)|(1<<j)),self.size))
                    sets[name,t]=total
                    if (active & ((1<<i)|(1<<j)))==((1<<i)|(1<<j)):
                        for d in (2,4,7,12):
                            c,k=('layer_c',name,i,d),('layer_k',name,i,d)
                            self.add_scaled(total,[(c,-1,size(t)),(k,1,size(t|(1<<j)))])
                            if t:
                                self.add_scaled(survived,[(c,-1,atom(t)),(k,1,atom(t|(1<<j)))])
            d,e,b=self.lower_d,self.lower_e,self.lower_b
            self.events_static[len(self.static)]=(j,i)
            self.static.append(self.rho-3*(sets['C',0]+d*sets['B',0]+e*sets['A',0]+(b+d)*sets['H',0]))

    def private_pivot(self):
        """In 1B the possible new maximum below vertex 1 is unique."""
        if 4 not in self.modes:
            return
        check(self.size==4 and self.colors[1]=='Y','private-pivot model')
        if self.modes[4]=='-':
            self.static.append(-1*self.mass[2])
            return
        check(self.modes[4]=='D','shared predecessor of the private maximum')
        pivot=4
        ext=list(self.order)
        ext.insert(int(self.modes[5]),pivot)
        self.ext_order=tuple(ext)
        g=self.get
        bmass={}
        for t in range(2,16):
            if t&2:
                if t==2:
                    bmass[t]=self.mass[2]
                else:
                    name=('second',t)
                    self.variables.add(name)
                    bmass[t]=Form({name:1})
                self.static.append(self.mass[t]-bmass[t])
                self.add_scaled(bmass[t],[(('eta',0),-1,g('p',t))])
        for t in bmass:
            self.static.append(bmass[t]-sum(bmass[t|(1<<j)] for j in indices(15^t,4)))
            for j in indices(15^t,4):
                self.add_scaled(bmass[t|(1<<j)],[(('lo',j),-1,bmass[t])])
        d,e,b=self.lower_d,self.lower_e,self.lower_b
        for i,j in combinations(ext,2):
            if pivot not in (i,j) or 1 in (i,j):
                continue
            cmp=Z0
            terms=[]
            for length in range(1,6):
                for w in permutations(range(5),length):
                    if pivot in w and (1 not in w or w.index(1)>w.index(pivot)):
                        continue
                    t=sum(1<<k for k in w if k!=pivot)
                    seen=pivot in w
                    mass=bmass[t] if seen else g('p',t)
                    new=(bmass[t]-sum(bmass[t|(1<<k)] for k in indices(15^t,4)) if seen
                         else self.mass[t]-bmass.get(t,Z0))
                    na=next((h for h,k in enumerate(w) if not self.ax&(1<<k)),length)
                    nb=next((h for h,k in enumerate(w) if not self.by&(1<<k)),length)
                    base=(2+2*d+e+b)+(1+e)*na+(1+d)*nb+na*nb+min(na,nb)
                    if w[-1]==i and j not in w:
                        cmp+=base*mass
                        if not seen:
                            cmp+=(1+e+nb)*g('A',t)+(1+d+na)*g('B',t)+g('R',t)+g('Q',t)
                    elif i not in w and j not in w:
                        # A new letter is drawn now; the supported original
                        # pivot retains its hazard under every further deletion.
                        key=(('lo',i) if i!=pivot else
                             ('eta',0) if t&2 else ('eta_after',1))
                        terms.append((key,-3,base*new))
            self.events_changing[len(self.changing)]=(j,i)
            self.add_scaled(self.rho-3*cmp,terms)
    def penultimate(self):
        if 6 not in self.modes:
            return
        n=self.size
        z=self.colors.index('T')
        pivot=n
        bz=1<<z
        mode=self.modes[6]
        theta=F(int(self.modes[8]),1000)
        ext=list(self.order)
        ext.insert(int(self.modes[7]),pivot)
        check(ext.index(pivot)<ext.index(z),'predecessor orientation')
        d,e,b=self.lower_d,self.lower_e,self.lower_b
        extra={}
        for t in range(bz,self.all+1):
            if not t&bz:
                continue
            if t==bz and n==4:
                extra[t]=self.mass[t]
            else:
                key=('penultimate',t)
                self.variables.add(key)
                extra[t]=Form({key:1})
            self.static.extend([self.mass[t]-extra[t],extra[t]-theta*self.get('p',t)])
            for o,act,active in (('A',self.ax,mode=='T'),('B',self.by,True)):
                if t & ~act:
                    continue
                if active:
                    self.add_scaled(self.residual(o,t)-extra[t],[(('lo',k),-1,extra[t])
                                       for k in indices(act & ~t,n)])
                else:
                    self.add_scaled(-1*self.residual(o,t),[(('hi_slot',o),1,self.mass[t]-extra[t])])
            if mode=='T' and not t & ~self.both:
                self.static.append(self.residual('K',t)-extra[t])
        for t in extra:
            self.static.append(extra[t]-sum(extra[t|(1<<k)] for k in indices(self.all^t,n)))
            for k in indices(self.all^t,n):
                self.add_scaled(extra[t|(1<<k)],[(('lo',k),-1,extra[t])])
        ax=self.ax|((1<<pivot) if mode=='T' else 0)
        by=self.by|(1<<pivot)
        for i,j in combinations(ext,2):
            if set((i,j))==set((pivot,z)) or (9 not in self.modes and pivot not in (i,j)):
                continue
            accum=Z0
            terms=[]
            for length in range(1,n+2):
                for w in permutations(range(n+1),length):
                    if pivot in w and (z not in w or w.index(z)>w.index(pivot)):
                        continue
                    t=sum(1<<k for k in w if k!=pivot)
                    seen=pivot in w
                    p=extra[t] if seen else self.get('p',t)
                    new=(extra[t]-sum(extra[t|(1<<k)] for k in indices(self.all^t,n)) if seen
                         else self.mass[t]-extra.get(t,Z0))
                    a=next((h for h,k in enumerate(w) if not ax&(1<<k)),length)
                    b0=next((h for h,k in enumerate(w) if not by&(1<<k)),length)
                    weight=2+2*d+e+b+(1+e)*a+(1+d)*b0+a*b0+min(a,b0)
                    if w[-1]==i and j not in w:
                        accum+=weight*p
                        if not seen:
                            accum+=(1+e+b0)*self.get('A',t)+(1+d+a)*self.get('B',t)
                            accum+=self.get('R',t)+self.get('Q',t)
                    elif i not in w and j not in w:
                        if i!=pivot:
                            terms.append((('lo',i),-3,weight*new))
                        elif t&bz:
                            accum+=theta*weight*new
                        else:
                            terms.append((('lo',z),-3,theta*weight*new))
            self.events_changing[len(self.changing)]=(j,i)
            self.add_scaled(self.rho-3*accum,terms)

        if 9 in self.modes:
            for target in ext:
                for mark,active in (('x',ax),('y',by)):
                    if not active&(1<<target):
                        continue
                    accum=Z0
                    for length in range(1,n+2):
                        for w in permutations(range(n+1),length):
                            if w[-1]!=target or any(not active&(1<<k) for k in w):
                                continue
                            if pivot in w and (z not in w or w.index(z)>w.index(pivot)):
                                continue
                            t=sum(1<<k for k in w if k!=pivot)
                            seen=pivot in w
                            p=extra[t] if seen else self.get('p',t)
                            other=by if mark=='x' else ax
                            k=next((h for h,v in enumerate(w) if not other&(1<<v)),length)
                            bonus=e if mark=='x' else d
                            accum+=(1+k+bonus+int(k==length))*p
                            if not seen:
                                o='A' if mark=='x' else 'B'
                                accum+=(1+k+bonus)*self.get(o,t)
                                accum+=self.get('B' if mark=='x' else 'A',t)+self.get('R',t)+self.get('Q',t)
                    self.events_changing[len(self.changing)]=(mark,target)
                    self.add_scaled(self.rho-3*accum,[])

    def parameters(self, lo, hi, limits):
        vals = {('lo',i):lo[i] for i in range(self.size)}
        vals.update({('hi',i):hi[i] for i in range(self.size)})
        for o,v in zip('AB',limits[:2]):
            vals['hi_slot',o] = v
            vals['hi_run',o] = v-1
        for private in 'YX':
            vals['group_lo',private] = sum(lo[i] for i,c in enumerate(self.colors) if c==private)
        for act in (self.ax,self.by):
            vals['inactive',act] = sum(lo[i] for i in indices(self.all^act,self.size))
        inactive = sum(lo[i] for i in indices(self.all^self.both,self.size))
        tau = sum(hi[i] for i in indices(self.both,self.size))
        # The direct run bound K<=E A,E B also covers the zero denominator.
        vals['tail_odds',0] = min(limits[:2])-1 if inactive==0 else min(min(limits[:2])-1,tau/inactive)
        vals['tail_slots',0] = 1+vals['tail_odds',0]
        for t in range(self.all+1):
            z = 1
            for i in indices(t,self.size):
                z *= lo[i]
            vals['product',t]=z
            for o,v in zip('AB',limits[:2]):
                vals['weighted',o,t]=v*z
        for j in range(self.size):
            for mask in range(self.all+1):
                vals['race',j,mask] = lo[j]*sum(factorial(bin(u).count('1'))*vals['product',u]
                                                for u in range(mask+1) if not u & ~mask)
            for o,act,v in (('A',self.ax,limits[0]),('B',self.by,limits[1])):
                active = bool(act & (1<<j))
                rem = act & ~(1<<j)
                last = vals['race',j,rem]/v if active else 0
                vals['one_mark',o,j] = last
                vals['marked_race',o,j] = last+lo[j]/v
        for j in range(self.size):
            alpha = lo[j]
            c = k = 0
            for d in range(1,21):
                c = (1-alpha)*c+alpha
                k = (1-alpha)*k+alpha*(d-1)
                if d in (2,4,7,12,20):
                    vals['survive',j,d],vals['rankcap',j,d] = c,k
                    for t in range(self.all+1):
                        vals['private_rankcap',j,d,t] = k*vals['product',t]
        for j in range(self.size):
            for name in 'ABC':
                if name=='C':
                    alpha=lo[j]*F(1,4)
                else:
                    alpha=vals['one_mark',name,j]
                    vals['inv_slots',name]=F(1)/limits['AB'.index(name)]
                c=k=0
                for d in range(1,13):
                    c=(1-alpha)*c+alpha
                    k=(1-alpha)*k+alpha*(d-1)
                    if d in (2,4,7,12):
                        vals['layer_c',name,j,d],vals['layer_k',name,j,d]=c,k
        for j,(o,i) in enumerate(self.slopes):
            vals['slope',o,i] = min(limits['AB'.index(o)],limits[j+4]) if len(limits)>4 else limits['AB'.index(o)]
        for j,o in enumerate('AB'):
            vals['cap_ratio',o]=limits[2+j] if len(limits)>2 else 8
        if self.modes.get(4)=='D':
            eta=max(0,1-limits[4+len(self.slopes)])
            vals['eta',0]=eta
            vals['eta_after',1]=eta*lo[1]
        return vals



GRID = 10**9
MULT = 10**10
BOUND = 8


def ceil_num(z):
    return -((-z)//1)


def homogeneous(model, form):
    row = Form(form)
    unit = row.pop('unit',0)
    return row+unit*model.get('p',0)


def row_specs(model, order):
    """Rows are nonnegative; endpoint parameters enter only during replay."""
    rows = [(r,[]) for r in model.static[2:]]
    for i in range(model.size):
        p=model.get('p',1<<i)
        rows.extend(((p,[(('lo',i),-1,ONE)]),(-1*p,[(('hi',i),1,ONE)])))
    for i,j in combinations(order,2):
        rows.append((model.rho-3*model.comps[j,i],model.missed.get((j,i),[])))
    rows+=model.changing
    result=[]
    for base,terms in rows:
        grouped={}
        for key,sign,r in terms:
            grouped[key]=grouped.get(key,Z0)+sign*r
        result.append((homogeneous(model,base),[(k,homogeneous(model,r)) for k,r in grouped.items() if r]))
    return result


def linear_upper(row, full):
    top = max(F(row.get(('m',t),0),factorial(bin(t).count('1'))) for t in range(1,full+1))
    return top+BOUND*sum(v for k,v in row.items() if k[0]!='m' and v>0)


class Cover:
    def __init__(self,family,order,modes):
        self.model = m = SuffixModel(family,modes,order)
        self.order=order
        self.specs=row_specs(m,order)
        r=m.get('p',0)
        self.targets=[(m.v,r),(m.u,r),(m.N,m.v),(m.N,m.u)]
        self.targets += [(m.get('p',1<<i)+m.get(o,1<<i),m.get('p',1<<i)) for o,i in m.slopes]
        if m.modes.get(4)=='D':
            self.targets.append((m.get('p',2)-m.mass[2],m.get('p',2)))
        self.param_count = len(self.targets)
        self.targets += [(m.get('p',1<<i),r) for i in range(m.size)]
        self.nodes=0
        self.steps=0
        self.leaves=0

    def initial(self,special):
        m=self.model
        lo=[F(0)]*m.size
        hi=[F(1)]*m.size
        for i,l,h in special:
            lo[i]=F(l,1000)
            hi[i]=F(h,1000)
        return lo,hi,[F(3),F(3),F(8),F(8)]+[F(3)]*len(m.slopes)+([F(1)] if m.modes.get(4)=='D' else [])

    def tighten_simplex(self,lo,hi):
        for i in range(len(lo)):
            lo[i]=max(lo[i],1-sum(hi[:i]+hi[i+1:]))
            hi[i]=min(hi[i],1-sum(lo[:i]+lo[i+1:]))

    def stage(self,lo,hi,lim):
        m=self.model
        vals=m.parameters(lo,hi,lim)
        cached={}
        def row(i):
            if i not in cached:
                base,terms=self.specs[i]
                z=Form(base)
                for k,r in terms:
                    z+=vals[k]*r
                cached[i]=[(name,ceil_num(value*GRID)) for name,value in z.items()]
            return cached[i]
        return row

    def combination(self,row,cert):
        out={}
        for i,v in cert:
            check(isinstance(v,int) and v>0 and 0<=i<len(self.specs),'invalid dual multiplier')
            for k,c in row(i):
                out[k]=out.get(k,0)+v*c
        return Form(out)

    def certify_step(self,row,lo,lim,op):
        # kind 0=upper ratio or mass, 1=lower mass. Endpoints are thousandths.
        kind,j,raw,cert=op
        high=F(raw,1000)
        numerator,den=self.targets[j]
        direction=1 if kind==0 else -1
        target=direction*high*den-direction*numerator
        den_floor=F(1) if not (4<=j<self.param_count) else lo[(self.model.slopes+[(None,1)])[j-4][1]]
        slack=F(1,100000)
        target=homogeneous(self.model,target-slack*den)
        d=GRID*MULT
        err=self.combination(row,cert)-d*target
        check(linear_upper(err,self.model.all)<=d*slack*den_floor,'unproved interval update')

    def replay(self,state,tree):
        lo,hi,lim=state
        code,*data=tree
        self.nodes+=1
        self.tighten_simplex(lo,hi)
        if code==0:
            check(any(a>b for a,b in zip(lo,hi)),'simplex interval')
            self.leaves+=1
            return
        if code==3:
            i=data[0]
            midpoint=(lo[i]+hi[i])/2
            check(lo[i]<midpoint<hi[i],'degenerate split')
            left=hi.copy()
            left[i]=midpoint
            right=lo.copy()
            right[i]=midpoint
            self.replay((lo.copy(),left,lim.copy()),data[1])
            self.replay((right,hi.copy(),lim.copy()),data[2])
            return
        row=self.stage(lo,hi,lim)
        if code==1:
            check(linear_upper(self.combination(row,data[0]),self.model.all)<0,'unproved empty box')
            self.leaves+=1
            return
        check(code==2,'unknown proof node')
        ops,rest=data
        for op in ops:
            self.certify_step(row,lo,lim,op)
        for kind,j,value,_ in ops:
            v=F(value,1000)
            if j<self.param_count:
                check(kind==0,'conditional upper bound orientation')
                lim[j]=min(lim[j],v)
            elif kind==0:
                hi[j-self.param_count]=min(hi[j-self.param_count],v)
            else:
                check(kind==1,'mass lower bound orientation')
                lo[j-self.param_count]=max(lo[j-self.param_count],v)
        self.steps+=len(ops)
        self.replay((lo,hi,lim),rest)


def determinant(a,b,c):
    return sum(a[i]*(b[(i+1)%3]*c[(i+2)%3]-b[(i+2)%3]*c[(i+1)%3])
               for i in range(3))


def seam_constants():
    def quartic(t):
        return t**4+3*t**3+t*t+t-1
    check(quartic(TLO)<0<quartic(THI),'quartic isolation')
    # Q occurs only negatively. Set it to zero for this outer polyhedron.
    cols=('unit','A','B','S')
    lines=[tuple(q.get(k,0) for k in cols) for q in SEAM]
    lines += [(0,1,0,0),(0,0,1,0),(0,0,0,1)]
    # Check the recession cone on the unit simplex before enumerating vertices.
    def vertices(rows):
        for a,b,c in combinations(rows,3):
            rows3=(a,b,c)
            columns=list(zip(*rows3))
            den=determinant(*columns[1:])
            if not den:
                continue
            vec=[]
            for i in (1,2,3):
                arg=list(columns[1:])
                arg[i-1]=tuple(-z for z in columns[0])
                vec.append(F(determinant(*arg),den))
            if all(r[0]+sum(z*x for z,x in zip(r[1:],vec))>=0 for r in rows):
                yield vec
    cones=[(0,*r[1:]) for r in lines]+[(-1,1,1,1),(1,-1,-1,-1)]
    check(not any(True for _ in vertices(cones)),'bounded seam polyhedron')
    verts=list(vertices(lines))
    check(bool(verts),'nonempty outer region')
    d,e,b,_=coeffs(TLO)
    for a,h,s in verts:
        n=2+a+h+s
        rho=(2+2*d+e+b)+(1+e)*a+(1+d)*h+s
        check(1+a<3 and 1+h<3 and s<2 and n<8,'global moment bounds')
        check(6*(1+h)>n and 100*rho>189*n,'mark hazard and normalization')
        du,eu,_,_=coeffs(THI)
        check(2*(s+(1+eu)*a)<rho and 2*(s+(1+du)*h)<rho,'mark versus every H letter')
    # Unique I_y maximum implies Q >= E B.
    unique=[]
    for row in SEAM:
        unique.append((row.get('unit',0),row.get('A',0),row.get('B',0)+row.get('Q',0),row.get('S',0)))
    unique += [(0,1,0,0),(0,0,1,0),(0,0,0,1)]
    uv=list(vertices(unique))
    check(uv and all(F(3186,10000)<beta<F(12,25) for _,beta,_ in uv),'unique-filter seam')
    check(F(3186,13186)>F(6,25),'unique-filter maximal hazard')
    d,e,b,_=coeffs(THI)
    check(all(1+d*x+e*y+(b+d)*k<F(12,5)
              for x,y,k in ((0,0,0),(1,0,0),(0,1,0),(F(1,2),F(1,2),F(1,2)))),
          'upper deletion normalization')


def scalar_checks():
    # log(3)=2 atanh(1/2). Bound the positive remainder geometrically.
    m=32
    lo=2*sum(F(1,(2*i+1)*2**(2*i+1)) for i in range(m))
    hi=lo+F(8,3*(2*m+1)*2**(2*m+1))
    check(F(438024,100000)<1+1/(3*(hi-1))<=1+1/(3*(lo-1))<F(438025,100000),
          'sharp log-concavity factor')
    for a,b in product(range(13),repeat=2):
        k=min(a,b)
        q=b*k-k*(k-1)//2
        r=a*k-k*(k-1)//2
        check(q+r==a*b+k and q==sum(b-j+1 for j in range(1,k+1))
              and r==sum(a-j+1 for j in range(1,k+1)),'layer sums')
        check((b+1)*(k+1)-(k+1)*k//2==q+b+1,'diagonal shift')

    eps=F(1,400)
    al,ah=F(24,100)-eps,F(24,100)+eps
    hl,hh=F(53,100)-eps,F(53,100)+eps
    el,ll=F(13,100)-eps,F(10,100)-eps
    tl,th=el+ll,el+ll+4*eps
    vl,vh=F(235,100)-eps,F(235,100)+eps
    low=(vl-1-th*vh)/hh
    high=(vh-1-(F(945-365,1000)-2*eps)+vh*(F(3,100)+2*eps))/hl
    inactive=th*(1-al)-2*el*ll
    check(0<inactive<hl and hl/(hl-inactive)<low<=high<2-ah*(1-tl)/hl,
          'entire raw-moment box excludes both predecessor types')

    # Four disjoint chains in each of two ordinal summands. The long chain
    # determines the two majority endpoints of the middle cut.
    for m in (2,3,4,20,10000):
        d=F(2*(5*m+2),2*m+2)-1
        check(3<=d<4 and F(2*m+1,3*m+1)>F(2,3),'width-four deletion gap')
    check(F(63,80)*F(8,27)==F(7,30),'near-terminal rank mass')


def chain_fixture():
    from functools import lru_cache
    n=(24,53,13,10)
    cx=(0,1,4,4)
    cy=(1,0,1,1)
    def dec(v,i):
        return v[:i]+(v[i]-1,)+v[i+1:]
    @lru_cache(None)
    def run(lens,cap):
        return sum((F(q,sum(lens))*(1+run(dec(lens,i),dec(cap,i)))
                    for i,q in enumerate(lens) if cap[i]),F(0))
    @lru_cache(None)
    def qr(lens,x,y):
        q=r=F(0)
        for i,ni in enumerate(lens):
            if x[i] and y[i]:
                ell,xx,yy=dec(lens,i),dec(x,i),dec(y,i)
                a,b=qr(ell,xx,yy)
                q+=F(ni,sum(lens))*(1+run(ell,yy)+a)
                r+=F(ni,sum(lens))*(1+run(ell,xx)+b)
        return q,r
    q,r=qr(n,cx,cy)
    u,v=1+run(n,cy),1+run(n,cx)
    check(tuple((10000*z)//1 for z in (u,v,q+r,q))==(16270,21859,9114,3575),
          'real four-chain moments')
    both=tuple(min(i,j) for i,j in zip(cx,cy))
    check(all(F(n[i],100)*run(dec(n,i),dec(both,i))==F(13,990) for i in (2,3)),
          'two individual common-run moments')
    check(1+run(n,(0,1,13,10))<F(219,100)
          and 1+run(n,(0,2,1,1))>F(259,100),'all top allowances at fixed lengths')
    from math import comb
    check(F(1,comb(77,24))<F(1,10**18),'one-cross-edge conditioning')


def fixture_slacks(family,order,modes,under,extra_types):
    """Use actual uniform words, independently assigning every LP coordinate."""
    m=SuffixModel(family,modes,order)
    nc=m.size
    colors=m.colors+extra_types
    labels=tuple(range(len(colors)))
    tops=tuple(range(nc))
    size=m.all
    pp=Form()
    def stats(word):
        a=next((i for i,j in enumerate(word) if colors[j] not in 'YT'),len(word))
        b=next((i for i,j in enumerate(word) if colors[j] not in 'XT'),len(word))
        k=min(a,b)
        return {'A':a,'B':b,'K':k,'R':a*k-k*(k-1)//2,'Q':b*k-k*(k-1)//2}
    for t in range(size+1):
        remaining=tuple(j for j in labels if j>=nc or not t&(1<<j))
        words=[w for w in permutations(remaining)
               if all(a not in w or w.index(a)<w.index(nc+h) for h,succ in enumerate(under) for a in succ)]
        if not t:
            total=len(words)
            fullwords=words
        for w in words:
            if w and w[0]>=nc:
                if t:
                    pp['m',t]=pp.get(('m',t),0)+1
                vals=stats(w)
                for x in 'ABKRQ':
                    if (x,t) in m.variables:
                        pp[x,t]=pp.get((x,t),0)+vals[x]
                for i,j in combinations(order,2):
                    if i in w and j in w and w.index(i)<w.index(j):
                        for kind,weight in (('race',1),('excessA',vals['A']),('excessB',vals['B']),
                                            ('excessC',vals['Q']+vals['R'])):
                            key=(kind+str(i)+str(j),t)
                            if key in m.variables:
                                pp[key]=pp.get(key,0)+weight
                if w[0]==nc:
                    for kind in ('second','penultimate'):
                        if (kind,t) in m.variables:
                            pp[kind,t]=pp.get((kind,t),0)+1
    pp=Form({z:F(a,total) for z,a in pp.items()})
    pp['unit']=1
    def value(row):
        return sum(c*pp.get(k,0) for k,c in row.items())
    ps=[value(m.get('p',1<<i)) for i in tops]
    u,v=value(m.u),value(m.v)
    lim=[v,u,value(m.N)/v,value(m.N)/u]
    lim+=[1+value(m.get(o,1<<i))/ps[i] for o,i in m.slopes]
    if m.modes.get(4)=='D':
        lim.append(1-value(m.mass[2])/ps[1])
    vals=m.parameters(ps,ps,lim)
    root=value(m.get('p',0))
    check(root==1,'atom normalization')
    # On a finite fixture replace each required minority upper cut by its
    # actual probability. All other inequality rows remain unchanged.
    d,e,b=m.lower_d,m.lower_e,m.lower_b
    pairmass={}
    markmass={}
    for w in fullwords:
        a0,b0,k0=(stats(w)[key] for key in 'ABK')
        weight=2+2*d+e+b+(1+e)*a0+(1+d)*b0+a0*b0+k0
        for j in labels:
            h=w.index(j)
            for mark,z in (('x',max(0,a0-h)*(1+b0+e)+max(0,k0-h)),
                           ('y',max(0,b0-h)*(1+a0+d)+max(0,k0-h))):
                markmass[mark,j]=markmass.get((mark,j),0)+F(z,total)
            for i in labels:
                if w.index(i)>h:
                    pairmass[i,j]=pairmass.get((i,j),0)+F(weight,total)
    for (mark,i),bound in m.marks.items():
        extra=sum(sign*vals[k]*value(r) for k,sign,r in m.late_marks.get((mark,i),[]))
        check(3*value(bound)-extra<=3*markmass[mark,i],'mark cylinder on finite words')
    for i,j in combinations(order,2):
        extra=sum(sign*vals[k]*value(r) for k,sign,r in m.missed.get((j,i),[]))
        check(3*value(m.comps[j,i])-extra<=3*pairmass.get((j,i),0),'pair cylinder on finite words')
    def correction(event):
        if event is None:
            return 0
        table=markmass if isinstance(event[0],str) else pairmass
        return 3*table.get(event,0)-value(m.rho)
    for j,row in enumerate(m.static[11:],11):
        val=value(row)+correction(m.events_static.get(j))
        check(val>=0,'static fixture row '+str(j))
        if j in m.events_static:
            check(val==0,'four-law comparison identity')
    for j,(base,terms) in enumerate(m.changing):
        z=value(base)+sum(sign*vals[k]*value(r) for k,sign,r in terms)
        check(z+correction(m.events_changing.get(j))>=0,'conditional fixture row '+str(j))
    return total


def scan_and_sharpness():
    from math import prod
    n=200
    m=n**3
    k=(m+1)*(1000*n-1100)//(1000*n)
    negative_prob=F(prod(range(k,k+n)),prod(range(m+1,m+n+1)))
    negative=negative_prob*F(k+n,(m+1+n)*(n+1))
    mean=F(n,n+1)-F(k,m+1)
    check(negative_prob<F(1,3) and 1+negative/mean>4,'two-chain extremizer approximation')

    edges=((0,1),(0,4),(2,5),(3,4))
    words=[w for w in permutations(range(6)) if all(w.index(a)<w.index(b) for a,b in edges)]
    d,e,b,_=coeffs(TLO)
    def weight(w):
        return 1+d*(w[-1]==4)+e*(w[-1]==5)+b*(w[-2:]==(4,5))+d*(w[-2:]==(5,4))
    sw=sum(weight(w) for w in words)
    count=0
    for pivot in range(4):
        marginal={}
        for w in words:
            s=tuple(i for i in w if i!=pivot)
            marginal[s]=marginal.get(s,0)+weight(w)
            check(weight(w)<=weight(s),'insertion weight envelope')
        inv=sum(weight(s) for s in marginal)/sw
        check(sum(z/sw*weight(s)/z for s,z in marginal.items())==inv,'inverse effective length')
        for a,b0 in permutations([i for i in range(6) if i!=pivot],2):
            change=sum(weight(w)*(int(w.index(pivot)<w.index(b0))-int(w.index(pivot)<w.index(a)))
                       for w in words)/sw
            small=sum(z*max(0,s.index(b0)-s.index(a)) for s,z in marginal.items())/sw
            large=sum(weight(w)*max(0,w.index(b0)-w.index(a)) for w in words)/sw
            overlap=sum(weight(w) for w in words if w.index(a)<w.index(pivot)<w.index(b0))/sw
            check(max(0,change)<=overlap and overlap**2<=small*inv and small+overlap==large,
                  'full-law scan')
            count+=1
    # The original moving-letter families have deletion ranks i +/- 2.
    m=65536
    check(F(m-9,2*(m+5))>F(499,1000) and F(m+2,2*(m-8))<F(501,1000),
          'inherited three-family middle comparison, both parities')
    check(F(7,360)*F(6,25)==F(7,1500) and F(109,12)>2*F(438025,100000),
          'near-terminal floor and two-step collision')
    return count


def pin_constant():
    def exp_bounds(x):
        m=16
        lo=sum(x**i/factorial(i) for i in range(m+1))
        return lo,lo+x**(m+1)/factorial(m+1)/(1-x/(m+2))
    el,eh=exp_bounds(F(1))
    _,up=exp_bounds(F(9,10))
    check((1-6/el*(eh/3)**10)*2**31>(10*up)**6,'uniform six-comparison pin')
    check(F(63,80*3)/F(7,250)>9 and F(7,30)/F(7,250)>8,
          'later vertices and chain complement in 1A')


def canonical_orders(family):
    c=TYPES[family]
    for o in permutations(range(len(c))):
        if all(o.index(i)<o.index(j) for i,j in combinations(range(len(c)),2) if c[i]==c[j]):
            yield o


def obligations():
    """Generate the full list from the alternatives of the theorems."""
    for f in ('3','XX','YY'):
        for o in canonical_orders(f):
            yield f,o,(),()
    for o in canonical_orders('1B'):
        if o!=(2,0,3,1):
            yield '1B',o,(),()
        else:
            yield '1B',o,((1,'Y'),),()
            yield '1B',o,((1,'D'),(4,'-')),()
            for j in range(o.index(1)+1):
                yield '1B',o,((1,'D'),(4,'D'),(5,str(j))),()
    paths={'1A':((2,0,1,3),(2,1,0,3)), 'shared':((0,1,2,3),(0,2,1,3))}
    for f,live in paths.items():
        for o in canonical_orders(f):
            if o not in live:
                yield f,o,(),()
                continue
            yield f,o,(),((3,0,330 if f=='1A' else 310),)
            if (f,o)==('1A',(2,0,1,3)):
                yield f,o,(),((2,28,1000),)
            elif (f,o)==('shared',(0,2,1,3)):
                yield f,o,(),((0,150,1000),)
            else:
                i,cap=(2,10) if f=='1A' else (0,12)
                for active in ('Y','D'):
                    yield f,o,((1,active),),((i,cap,1000),)
    paths={'3At':((0,1,2),),'3AD':((0,1,2,3),),'3AY':((1,0,2,3),(1,2,0,3))}
    for f,live in paths.items():
        for o in canonical_orders(f):
            if o not in live:
                yield f,o,(),()
                continue
            for kind in ('X','T'):
                for i in range(len(o)):
                    if f=='3At':
                        cut=200 if (kind,i)==('X',0) else 150
                    else:
                        cut=250
                    rare=(f,o,kind,i)==('3AY',(1,2,0,3),'T',1)
                    modes=((6,kind),(7,str(i)),(8,str(270 if rare else cut)))
                    yield f,o,modes+(((9,'all'),) if rare else ()),()


def replay_all():
    import base64
    import json
    import zlib
    data=json.loads(zlib.decompress(base64.b64decode(CERTIFICATES)))
    expected=list(obligations())
    check(len(data)==len(expected),'incomplete list of covers')
    counts={}
    for (family,order,modes,special),tree in zip(expected,data):
        cv=Cover(family,order,modes)
        cv.replay(cv.initial(special),tree)
        out=counts.setdefault(family,[0,0,0,0])
        for i,v in enumerate((1,cv.nodes,cv.leaves,cv.steps)):
            out[i]+=v
    return counts


def run_stage2_checks():
    seam_constants()
    scalar_checks()
    chain_fixture()
    pin_constant()
    scan=scan_and_sharpness()
    fixtures=[
        ('1B',(2,0,3,1),((1,'D'),(4,'D'),(5,'1')),((1,),(0,),(2,3),(3,)),'DXTT'),
        ('3At',(0,1,2),((6,'T'),(7,'0'),(8,'150')),((2,),(2,),(0,),(1,)),'TXDY'),
        ('3AY',(1,2,0,3),((6,'T'),(7,'1'),(8,'100'),(9,'all')),((3,),(1,),(0,),(2,)),'TYDY'),
        ('XX',(0,2,3,1),(),((0,),(1,),(2,),(3,)),'XXYT'),
        ('YY',(1,0,3,2),(),((0,),(1,),(2,),(3,)),'XYYT'),
        ('1A',(2,0,1,3),(),((0,),(1,),(2,),(3,)),'DYTT'),
        ('shared',(0,2,1,3),(),((0,),(1,),(2,),(3,)),'XYDT')]
    totals=[fixture_slacks(*f) for f in fixtures]
    counts=replay_all()
    print('Family       covers   nodes   leaves  interval bounds')
    for fam in ('1B','3','XX','YY','shared','1A','3At','3AD','3AY'):
        print('{:<10s} {:>6d} {:>7d} {:>7d} {:>10d}'.format(fam,*counts[fam]))
    print('Closed: 1B, 3B with three maxima, double X, double Y.')
    print('Open: 1A, 3A, shared-fourth 3B. All require z_L or z last in H majority.')
    print('1A: earlier true mass < 7/250; reversed private order < 1/100.')
    print('3A: individual h_u/p < 27/100. Shared 3B: x-private mass < 3/20.')
    print('Full scan: 9; sharp scalar factor in (4.38024, 4.38025).')
    print('Exact raw moment neighborhood excluded: radius 1/400.')
    print('Finite H word counts:',*totals,'; signed scan tests:',scan)

# Embedded data: zlib-compressed JSON arrays of nonnegative integer dual multipliers,
# rational interval updates and bisections, in obligations() order.
CERTIFICATES = (
    b'eNrsnWmyG0euhTekHzkPa3nR+9/GOx+ALFbR8qDJurKtiO4wecliVSYS48HB//1f+fR//5c+pU+lrab/rJ9q2rvsvmfL//v0f/1T'
    b'LSvltuosXa+XXrehl2VtvdxDX6xtDb059Tqn8v7G/DRran3NltL//qe30qf8Ka+27ddKqbNuXX83+7W8Zs9db7Vqv9bHWvp2mfFr'
    b'rYyRatX9xa+9vTE/ZX125aQLrfg53VJJ8XNrjaybydxb+1RHG7ks3WrS61I/6dHT0r3GN7UaJRVflrz0GK3OVOyreYw+xyipFf/q'
    b'2nqovLVq/l3dex36qj5ac2215JXskVpbeuql/675U61zl6FP8nhal1JbHj3P4o97e+1X3Z+0+v4oVU/Ck/v91J3SWnu07rfTmxaj'
    b'602/kJ5DT92qr0nWdXTndp2885g5t2aXmWmOknsv22+o9FxKj6fWdYakYVQt+tnK9KnluFBNq2ovtCa+QkU/P8tsZdlz6zpa/bVy'
    b'LFjbJac9M1Jh92RPlXpdpe0aT6WbyVtrn+0SWt6lzV3xjFrRIknJvBxarDRb1SZVHmWsT5JZfX0n1nbsT9r3lnNOi0uv/anr7yut'
    b'0f33XwdhTN/xLrnTE+WeTDR7rmXOXKtdX/uYusSn9s7LXD9pEbWxY42QJcnc6JKlGjsw5lySrX0kt6ee86jLlhbJXan2og1s83ZO'
    b'SopTKYHeqeSS42a0eDMNLYjdjJZx8vN1+83k0mbui9vzu9HPsza2F+yjRHntpHMSd7N0Ije7l885ammustuUKLzOUWWvJba9JK1u'
    b'nVy9ftIaZYmMjqLtWptJG69zdZ14VnMk/2qb2lBJXa7+3SkRl9z0HmKTl+SxZ61tux0ltkfKR9fUrpgI6Sl75b+XCSvyoBNZ/VXV'
    b'7eoZUy+2AByt1iUtTQ8UR2sPnZlSbH9YgZHH1k2nS5FUnQP92/N1ZtbSbXRdenUpzFFDLGsbPQ2TQ9ZegrHrMP2HHOypZ1kmwrqt'
    b'qjOrI2RSwm3pdFedEdMApj73KiioS3tqmxDT+jpxpWRbSqmFPFZZpvskgDrSW3p6uYjM3ObcOmIurnluSUBrdjozt5XK7ElfCAFZ'
    b'KZU97Gy5Gl+79FJLjRtpXQ+ZULbvByYNl9HVetcRbKas+6fR9WuSw5Rdl0vXaiG0LiGje0nUR6h+7qBoO+voIzZIpkBnZPtm647q'
    b'3py3bBo3S5yqFm9sSd56HRgd0HN6mzSylsdPr3RhS0W/vfzAaEmXtHI1O8OmTUlvlvFJNRToGPpAqpcC1cHWxq5j5sbWpbqU2Ii7'
    b'kSIYeinD+Tov0t8mMJI13cnuJTQHRmZXuxX99tKySXv6YUSOpTp1N2O1OKxaliptvs5hlbwtNMewm88TQ6ZtnzrAtjYdM8E/2eF+'
    b'FmvyQmftdial7E2QNkqnTNdsrEWS0Eko+6VoddyXLEgshiRcx33ojO/4uSzJyCXJcK/4PekKzKPMfvxew2S5Ge5abF1d2nna5myZ'
    b'MW3WlOL3zWkymdJwMx9tNgcug84nb6Aqd8fHyEd2TRDsAC45EWZlpH7LWTAtqCygPrUv9bZyb0sLsPelZWRL3AhNqcEkWxEHaU1d'
    b'sKcwY9gNmcAQ4t7REqNMv7GmNa06SOMsHHrZv9k/YbtwBHI9y9i2bju1c+R0AKQNSwqFo0M7cihN/IC5t/tg0u6ytbWGGtRiykvS'
    b'wQjJlQJJO07dlCeg7U36/x6/qj2SdDST5L1QZhJ+feUoQt1yxbDU2FspRSzJyvtyQiRadl+SJozGnr5vcsN6l3I/co2RkRDGLuku'
    b'Ek7B+Px9SaalQeQL1tt9SZ/sdkm9tLWO8BHxWga6r9Qa6yXVqK13Z4SzKQVm5rGbLpdrJ3kcfqMyw1XbGpsod7alPGsYR5mNKn1e'
    b'1lkReWnycnT4j7QPfCCZ732EvcruaKfry5eR7zTblLPXXDuPpAXkDNkN6UFkr9MyNS+NsJH/ekyETtcc9ifZPYn1aLnYWa+yB9p6'
    b'hKq501NyG3J+MZZ6be5v4qxy2fEJF2tJOGYseaq8TrbzWsAtb7iXS61k3cbsZ8Gxpzqouj4v5YdgT+0xbdF0m/I9OSnzyAkWRxI+'
    b'Y1G0u3tJ+//v3V786yONvL8+0shfE2mgI39MpJE/fKSRPx9pYPy0g+WEFgozUHPnO1Xe0XRhkKjLIhIMrHGOZJYub/y6Vl5nle11'
    b'T6rLN8fxqcMc/dnRDdJUwxZ+mSqabPy6TKmOmjyrY6f1q1Jd2rr3U9OGuRJVv6VjyL36KZGN0SHt7ofoueSO6aQWM16ySDLiCjPk'
    b'nFS/d8mAIhot1vGL5UMicemSBPlkuhGpz3J5xjwNLu2RfGnyVhWprZvntUx+dYPD/zwiNNGTa+flSB63TwYiY/FH3KBkTk7xPoE0'
    b'TyrHz70hblBhkc6pLMm5QUwfar8e/bynHkc3tFPcYMHS6AjVhzNmwYu2mjBqynDVGe4FfmeT89HDvdD9ZNmiluLsFD2+tGxy05Q/'
    b'DWnuPBRshcwXDt6SgOXjPWcEfaabtpD/JeuzFGO068wrZDphrzTv1IoWl0a9bvr6MhuuG7IdlNDs41foCEglvMI5RblyjrSrZ8vG'
    b'lPeK9Twron3e0q054h20v6IF+ZX7pkam7SBe99CHi0sYGyDVOMdxlQshiQzF8b50W3JNYrt0UzIifa5w4yuSsySzR49KXrn0NPGw'
    b'wEIPJ1PtlsL9np490JInTHBVfO+5lZEUAa4Wno/WoZsbl0I1djsaxxOSi7/Y2OW3pgBJfl0q4VYXnF6p73LZEx1yeTat97gzHJYm'
    b'vbTHpRTL3r5GEo+FUPiGSR1K6lc9IaAeSRZ7HpWtfUjSfft4Qgv3pKYIRaWzJU1SNuWSHrwD+SftLFHKQxpJtvkWi/pxk3nXydTF'
    b'fIXWQnjbDBdsS3Hprma5QiyFC2uevZqKAKXMR7hgOlM6BArjrhsZugcc53zdiKRwmnN5qWXpwghymvy1RMBs5x7vZ0um/U5GkkTq'
    b'7pZLtIw7sdKM0F1rJfXS61FKOG/SCD2O/EIBaVvTuS/dqLyLUk/uBLssjb/GfOn4hQMzeJoZunCYm9Us9pYqRI4UrZp3VDdaTX7U'
    b'HOaPS3FL50gz+h5uKRmLp/elhVLLOkbdPr11RCdnK7vsoch1TMifyHv7EQmmmj9SgkkOzT8+wYQafiWYzCp8gAQT1uqWYOKMf8QE'
    b'Eyf+SxNMbhpzsTOZ0g651JGWmI4erp7McPH8cEaxFv2e9tZ/UodBT2ch15YxKXp0PejZoEb+ScHGpVR2x48NR2qQVSBYH694kwBl'
    b'9OOpSS/iedX8vTy1u2eGfN09tw/hqd09M27w7rn9JE/t7plxS3fP7ed4ajfPrNSn5/ZTPTWO4Afx1GQu7q4ZntrNcft5nhoJvJtr'
    b'pvu6O25/n6dm/tHH8NT2wzUzF/LluH1HT21LIDqiGpq7Tj1xNr0hV2donUxUZKb1czKTnjcgF1coCJoOnUTXTVdqLily2jLyOmQg'
    b'VnhpSyqtYBWOl7ayFm32kr5Hlqqmew5Kr2t9Zqn09G9vkJqXCGK3vjltRabilpTy33/krfj95xv6ffkpO2Gp/Y12f+PLEluzvBJb'
    b'ulRrn0yTSi2YlZePho5qteZmO8av3974wlxYX7dcWFxMvooElsNwKYI/zY61/siO6V6Qo4aXaCJXn9kyFvU36TKdrj/9nd6ev6MV'
    b'/YLfieVbVado4kbFD+e/lKjTWt0TdVz7lanzSzfy0UXCddLp+a+k7qp5KrfcHZf+TfKufF3yrq/fgQno16RYXD0iFjJiaXq0sAis'
    b'pBQi1Y73PBB2O6DSo/gIvOymI3Rc9MY0Y2JZA3ngzw/s9PhAtcBRPnGS0vwekV1Zz8hulkdkZzt1D+04wo/QjmN2C+18M0vD7dEO'
    b'lHOmdXWdDQzEtwV/Zb0Ff1rie/Bn+3+P/rjhR/THDd+jP24Qzwo/DPdt/ux4cH82HizrEQ+ibF8RnGUQ7hEhgnfDI3C47wGiHe57'
    b'hMgqvSLEm1L54htp6zvfiKuCP/didF93L0b3dXNCXE5uXo0pjrtbY8by7tdwJze/5lIl3x6e6k4f4Sm3+oo+/VZv4apb7Stc/Q7w'
    b'B5bqDn/Qob/DH2xT7vgH7uCBf2iohe+Ff+BIP/APWIsb/sGtxQ0AYTJyB0BwO18JgNCPPwAQyOsdAGH65I6AsLW4IyAkb5JpGSEF'
    b'DF5sbyjpOwLClutrERDc0R0BYbvzgECgcdHIrHGxqjB38ARFcAufA0U0L1lzLtP171JEdbvbpdOK3fTNl3BNheIKUWcoaNmiIQWX'
    b'YzPlYdhSZNdL0rUyYdOCYHMESDJk90HmJ4runZzKWW05QJKzPc5iy7fT71bz2GyjcUFA6b3U1Lff5vO+ZnrcdNWp//bbzH8Ft4A4'
    b'3nALeCA33AI+2wO4gLP4fAOX+w5lqLU/sQwuvy8sA6LyWyxD+RosAzd/wzLYvdzBDPbTNzCDSekdzNBcB7+DGaRcSWbJTLpu46Ky'
    b'3K25w6X9lVo6ig2JH9IO1fUazj/wFP4oP4TYcO/papiILZNn1wK7ZRvPN+QsyjpNORzd/VZ8ZqyPh+SVoFZeljSl+0ZE9PeP48rf'
    b'P97fPh52IY/sH8e1UjwR8YspDaka7W06joyVBOy5WwH31KUl/dEbhvjxmn2V5yyN0GJt5YnILtvx/ynRZh8/N9rU779Fm1oTfG1Z'
    b'wvSlMIreH9GmpWTv0ebwMpNljL84tuy/WGy5viW2/LJQsv9xKCnvXkpZh0QP+4FCyf67oaT2NffqpkAfIRayXNjk17idZkZoanka'
    b'joxlErMsntzeSg7VqvIJNL+iJj2eY2qlXOT+6c738uy0tIdMTpZnbX8nShtJW7SuLTFUiczlMWGjgBzRHn9NiUGq+FFi4LzeygEm'
    b'M4+ag573DS1S34oOJjaPqoNHC7eqAydFfnXRx3ZrX1h0wC2+Fx2Acd8KBFqU/aw68Aj3qoS7UfcyhLvS9zoEt/yoQ3gWSs5awWGe'
    b'ETDrUjN1Uv37KBM53+Q6vaT7h7UKvJtHrYIbv9cmbO1vtQszRQWonsTRXTPK4vfyhan3R/3CAqRH/YLDd69fxI1LBJfkLe35hRUN'
    b'3fajgmHO+a3CYSf0XtIwebiXNCwJ+ChpyKDeShqRrsiYJd1EGnHPWaeO4E1h1EeMyv+8/mJ5klv9BQ39qr+YrrsXYEyN3iswtrn3'
    b'Cgwr+VaBMZ39Fwod3Mu90GGh+VWosG2+Vzpwem91EGRTPpU2NTaMW71XQlwOb5UQs8WVfJTE7GSV8d1l2GtJscVyEokIFDN/yDTD'
    b'X6iW6Fbu1RIHxZ7yht3KvXoi/Xqvnpj03csnZgFu9RO7sVf95FYuaVtujsQyjmg1EW37PP4mtVZrGC09ts6VnW6MlDaBoH3Y6shY'
    b'kMGgpmLpUml7zs/gB02/k2tpo2yw8yYqkhj58LLaw3wQCxgk5KuP32ZGvkc6VGv6SG72L0uPfudcJ+rlkbnU7Xxh8pMkPsBTzE85'
    b'h+X+zi+Z/HzCYXr5WcnP5y+TS7/d1k9MfrZfKPlZ/jT5eUFzJjbC/WugOXp8ydo80Bwd85VicfgT1isWQy436cgUFRUcQLRoO6ZQ'
    b'H5eSK/NaChYmT3+95EZqHXXBCKwJtCXJusTxnAsNMkl+zffwnHHW7o6xlOrDcf46R5kqyFfDc/7UU0ZP3j1jjsLdc/46T5n8gTQp'
    b'x29Pd9XIquEuFoXpX+wW1/TmruIn3/3ivp5+8/fyk0nYmg0bUs4nbnl/hz1kKRSDvdKIX+Q631zlvp6u9I9znSlXggFM60Pq9C93'
    b'nXFxPorrrHu5+8ba1bvn/BWuMrd298VNEPeWn5zn1Qr4fTzj8nE84/LwjM1n/y6esb6WUN0zn2yBJDi5aykVKG9PMrscYknpXyEx'
    b'GRaPc+xndyUn6JVUy583QETane+Ssv3zFK3k4bv1sf30FG19y8lKf/1+yvYLU7T1mZK1i7/3xv2FDG3/52VotRC/YIZ27M9naKmY'
    b'ELMM1zI6jFSHTA+QRJjUU83iDCqM1MnMk1jzE6lWeQHLnLiF4tWjpLyjwxi9XqkkG1ixdA5ilRZu3tJax/MT1WhVhs7bZb/nlDhK'
    b'dE+JuSty1NFb7W/J14718fO16VfN16ZfMl/LBjw9xvHtCdzf+pyK8rA6dblPwy1vDo7Erq5v8Tnbf+naz/mc6Q/Ts1/jY2aihL5p'
    b'VL5svB5cUXlP/9BsbHumX9+Ss1/qc7rYr8klZUvT3QnV4SEBayLcDKHQUWlHj7QODsm0HZdIPIxtCyxVWxZIB/yYKC0M9WvLlGKi'
    b'yGPKPdzN+xd0NZw/yU70eLRPhnrSjR6PdgwQNg7HaGYPCqwj+/ukRn5jpKReH0bJTvQ350qkc36ckeKWH0aq/AAj9c2ZEe7ybpEs'
    b'CXW3SN8vD1JI5U0QSimUw4J1BLV64c6/3iK1p0Wiyv7tFknqoTVASfPE0Hcb9W0W6WaC+vqmhHLkZxRkyorM+m0WinLSRy0oapPv'
    b'FgvoxBdYrO+Zd98fx/48e6nGt+U8AvYqWdUWkVy4J0FoedDH/JGb0QARO4c4N0qA6Urq3V5yT1lHz2u0MkfyoBVPV0ufWAAlzalj'
    b'GM3D6e2NSnSmwyDlYeZpjsdr16MFTTHaMUdF0q0n1G/8HdXDsT9U9XDsL6oe/oqVQfyfl/5s45sLcl/dFpG+oyL/jhqq1l+mMoi4'
    b'/tjKoMLVX6oyWN/a9qmyfXtK5vtWBt8a95H8by8EWmvnw4nGb5SPaNu39neoBKY/qQR+ub/7rZ5r/faK3t/oudb5YzTvl3uqdX5g'
    b'T7X+YT3v7/NUv5sd+HZPtdbvWZ0LMacLqDVn53aAZ6XrS2uTfreAZyf6hxXwvovCzz9A4XvMrf91nZk+9zdnPNobFiT/oiag/HQT'
    b'0J4moI3vYQLe0+k/yAR8pORFbR/YJDxpYCR1P8skzI9jEubDJCDEf59JSAMPqebILIGF6LAZeBJMkb6EIAXauRrFS/LlTbB3J53/'
    b'1b0lh3ZH+f59eywi3fX8QE/PD/Bgll7Jp1cTUFSa9GH/moiQPweAYIw+S23805IOf9ZjN36L4HhAKUr+axiOs4HF5HjX7bqjmaAW'
    b'g2/TRgYSfnnGBxSHLIbWLHuDbcnP19YNjCSsy4oW6zwe/RhR8AmSlwv8pRNjXeTjjvr4C3e2/vjOQPp/9Z29kB3ThW5RoR70IbjV'
    b'lPJLOkP9atKVMiyAd9zSUIyXEltepvI25NtrRE4aOEOZ8MBOkM3YNQAvOBtz7UgqSDGaizV9oMsn4zRETR9TJj25MSe9XYm9+xsm'
    b'5oCLZIrnjYe7rur07XVTZ1tOMcAhRvPSJ35WC/CKfnWc5dpMCqD9eoWdf3zCchG03S4zSrc27xlt3pNEbA76CLyMvvWjkTRhucC5'
    b'RJZTWpqD89pKGS9jk+jX+upJtH/zavPuWPHRX23eRSaMpvU3LVbKETVtosx3KaHFpBLljHt3IpmiAW3DGOF4SPbkN2MSom/77Y0N'
    b'QYQ9/bhM1yZ1nC6Gi9sbL0KLdvy0hpK/Mq8yab0Vo9T37beu7VQuT4Y2bijh5qXlHm+0CYVrwYt2egKZ9Mc7LzTaDtIA7bFCk6O7'
    b'GqT8TdLYj+Mop4vlctYgbZgc5Vm2EcSyHoW6K7DpMk6rOk5JpyHcPlPS+zvuf8lIlpgfw11nZgrIQfH6hk8IKNSg+/HJoP9ZnWWr'
    b'n2OVsKyf6ZPaP0860Z3SJE9Z3koCrvqRo3+VdqIRKphG8kE4dFLvHTfK7Z49slzA2tvFPgBJSDWy0nTk9PlGoyvMjumc+UYv0UIH'
    b'oCMyYuJLvuSMtpyO76TDDMFG9O5WsoKzX+t//7NpR0k/ujRduyF1VUhT9mM09CxyxNtVKpD+1Nb0eXl9UITO/FBZLL6xnvz+4rfy'
    b'2cU3sSp+nZhmkQJGN+VoyRXerhtWUoSRyw4rwBoXmrDiJDZC4iVJM4RBe/xK7ItsDCna3i83UsGp5GzNywV5vXF5tKsGIE9+EsFi'
    b'ds1bjDYVwxIhk3QgvMmecS7mD+FDnV8HVC9tVZcrYuP1XEke9YjGfZi8B+z8Lb+CURknSDiON2mMXsu5jK+8s74D00ZNwem/AuPo'
    b'PP07BRU0VS+pah3OC5JBxD6jqkqyuDgbInPCCK2laZ24Mn2SDMl3m0GPqNVXvAp5jiXQU7LdkK5K6XI4odfwMQzZWWgkAWY3FcsA'
    b'u0mKwUyGZcvMi8Tl9zjeOrIr4afn56XFkH8ZIZdiOdFNOlgx9WHL0NUUXmSHDOSt25VzLA+hXXG+AmNc+bPRdP+t7tl3HT+Qv6O4'
    b'GYGwbnlUcFB22VICgAHCZ+/mrfgX2uioFv2993wfhWLhT3XfC6urdawO4rWkrqELIh7KsB5LlR+IDpDKaepjkKkbSy6bdyZyN3oa'
    b'mbHtjLQTPgipBLxEew3ZBXmAktxqMiEE/9NNEFRvhBr6xDxcOHI/5PTEoAc2T+ZAntiI1YJU23lKV6zeVHQ8nVuudp5e/gnRob22'
    b'YAyfLDuZyo+ocPb17XRxk0FDaeG1f0h2ON2ggmk9MqDmX6IK2tIf4RgJUB6Jl5K/NBPT2jt/eEQw1xzFlnBggyZ7GNRvR9oNizwZ'
    b'HBT9LHoMLWY97FvE090dkGT6odACdSKpx2un/WpyE8rlFgNYowZ55QhBEAynPrJ6h9EzejuChTsEthnisR9Yypx/2NQY6aTvOuHu'
    b'myneWKxNE4bWL68fzvlGcv2LON9sM+U/UZ+dc/1sFri/m/PtLzG8wf/8F4a4lfUY4gYX2m2I229Jx7iZ+xi3i2PszHEz7/Q2x42b'
    b'/c0ct68iRJOY/DEh2j+R/yx/koMttR0eq5Yr06sffLONUW6jB5638KRuPwZMDTpiawU2AFb0DWkQL8cnMpVaVvPdrF0l42nlGFBL'
    b'amLVbM6OwjUtL7To3YmsGzTW0jbNccKKOOR4+HRDWZfJbMQz/xDUMMUd5he0aGwxuU/bWevrMmMjV8XnxEw7SLrgPJRsE+vQvHuo'
    b'GCH7wouqJ9RHR+sX1iURqIASFTNGKSh8QaCO6m3kqVrUQ9D4hXPtyU6piUIlLM0IyvXcuThnkonxhvs9HMzv7k61/cHdqfKN7tQv'
    b'gSFrD+9ppg/rPfVyd5dIwd58qe/rPf1I5yj/bOeofzD+2/IT+W/Lz/V8OG0/zfPRj39Yz4dI6V/o+TQpDu2OayxUfhrLJZXlSbT4'
    b'Hq4rqRTt8XQ/iLTV7pa3QqRAg0rOonNFt4Fh4IUN32LTfaQTCW4i/YCAbuOTle5OMVJEJoTmFADuloCjqLLkaZh2hpRR4jEqxuSq'
    b'+BZTJM3xPJbWlb7WN4YPn7GZ7LrXfSrA2h89lXeFsclErPgMx9ZMDMIOuA+tjzIIAeQhp9sKTWFXopKzJMUwwrnRIqSELgzvRo5Q'
    b'Ip96DpbObJJJ2PV//1WXP0R1+XP8AD+qutz+qy7/V13+r7r80avL1LAetWN+f8sw9tVW/6r683/V5l+52gwBwn/V5p9RbR4/urrs'
    b'YnIrad/KzZQiLSr0sEYKCWzlGYMgdazdc98DHsoyAk+abRBGunpIdLhkW6svH8Poknmm5BK7dE6yb01DHqOEpwGLFcqN3FC7HlUx'
    b'vwsTZb+3dDq6Ihecbs8XatOkKz1jmW0qQt5SPD78tAy8VGqwPowQqnQD7tYoUksoFfg2i0cpUuMv6lv+9yUxm0vBdYSzk67RSnKi'
    b'nBo1hp5oMWrSm/av4e6VYbizNHM9MRKaQJYhR1WW3bDUgwNJO+2slUEi0WaPI1F1u8tzJozrGtr17njbyvBExS8AxM02sZkdyHht'
    b'z461zLzK3E6Lmgz/HPng1PXHaUB8RxK0HXlZoh6Zu1gqQPtT6qU7g5BVqCX8RlB05l3YLDLdS44KteyRT52OtYNdaaRT7ye1usH8'
    b'BlCZab/SkaO7XsnWviu9p804DXMwb0lkLzywAr5cQ4tQodZKXHgBKtQLkK703H8V6n9XhXr/KhXq+vdWqCdHBDTQGv/sgrRT83yY'
    b'nOssv9LMsf+qzf9Vm39czpVGOUWqnjQkk4pLE7a3DuP3dQZN7kB61FQdyEUdfV1qnGozEt0swpaTIQVfGlbWXlIDlmJ2jk8IN6UU'
    b's9TJmDEGQC5pki9qIsIsG6lM3Nt6asIE+zQgHuCh7G1FQk+OphVKyNVd/CJlppMqXyedbZOO1vVij0DqaUukvcelpJ066ZSIE4xa'
    b'3oA1rYAsz7icVZWowzCwxjU3h8i+9/9yqB8kh7r+ITnUL0mZQnr0w1KmxCH9M8ncv5hD/TemSFkw6SzFxeQL/vk502/MkXri43aJ'
    b'b02a/iZn+q1Z1P9ypr9WznT8rUlSv9f7L+jHFYPAcUpn8kuXf3m+t+cvfJT2vHGTo8ej/dmj4NyhfbUGkr3vkwH+5Hnfv5Jn5YH/'
    b'JM/anllVHvGZd/3iPOs3dB21v7PrqEoLytkNZ07acCqozyHycghWc8Rnd66r6fSdUEvQemL2gEG4uoYso6+FgkZpV506O6gLYVTo'
    b'G73z2zIATKY152pPReXGw+ccsJtUDREUHnE494oXFHZUi4XheS8wDnhbDU1JUKwozvbO/GxhjPSZ9+Sws9JnKWgXdIbgv9Bi1NNi'
    b'JGXUaHw5VCINvoxSxvH8IT6xPpqzqoMJvKUcL0cX75CAHBmQSiIuKZHeNYmX9+zU9jbCdxk9i1GEyBYZ5csIwGhjIsEgifpx05nG'
    b'kzIZDtrmceXe3thO4rjhsy8fLuP5ASKOb2b0tsl3d8oRAoPvwUHywXOctxDmi3uF1pfcJXrjQ6Jdf71WoB+Mdl3/ZV7/uZnXj5bd'
    b'5OyyeMl1CPxsUI/XEkcX1ChdvDG8V8fIm7bbur0glJ+VjEWMedwARJetSfE51jCHlSi6MuaA1FSK5OXj9cZJY8TN6WqmS7vlUw73'
    b'ZNVsOJNewCbvkmVj0okJ75+2TNbt06U8Pm1+vf44ZyQpFMazm9kbsnFvLEEBc7y9Hs/XWuTFdBBXFE5HlJecqbE/aj/M07n5aP0w'
    b'3sfYoLnb9Pn/EsXb5yy+d163D1W8rQ+XAej339Ve/ANdiLZ/tgvhvPZf0k0M9blskrkF/ce3E7f9pe3E5LON/Y48df6+boYN4/yJ'
    b'bga//19TzX9NNccFktpnKoybMMSKKog7MwRVMIZOn+dara5S3eeRlyIzNGfMTZlb+to31cq9S8tuqEs9ox5MkutJGdpiVgXgNpwX'
    b'Uap8ZgD01feE5ZH6qDpQpu5kmmVxE4jMkyiu9sNh0kn2wclbPWmjj3cYc5sXvvB5mPsw51wXKaWUpyz26YIBG0nLTw2fp0F3WrfP'
    b'HKwSpOpEldfBMJrMdfk8ibLbtMzI9/d5LNf6bT6PsQjZoMOy5n89wN8jfdM+cPqGmvPNy2kfM33zZc3KHzZ989OblbmDjwScyz8v'
    b'fdN+dvqm/Mz0TfkXpm8oBGbud+Toemig7cM3k+jS4HopQT3sYXKDwjkXA4eYp7+3lUuDxHlTQat2niTP0s85OP4TZnPRTLDsr/gu'
    b'2DLJ86qnxZeaneTA9BoaR+daB9i58BkBJV0hAfF23/KJ7VzdX0E6PSDU9go5/M+319ZrqIhyXakh5swOKPqi9ZAqXkfbHCJzzhFs'
    b'4KVcvo/Mj/yQGDXYoZ5PJZphLN9jgzd95Ba+jzTFkneQ2xnY2BmQs5wAhf7opGPsjp1O8CfGOeq4/pjsz7d7Qn0YuyI0/+O7F7LG'
    b'+jdmf95Y/csHzv60fwI9CrMKfq7H4YMAvjDbIyU65RjsnX64C6L7+2kuiI3k+IkuiA0k+FkuCDwbHzW1U9u/ErsPKEyC60B2CGcH'
    b'6PTI7NAmWV2rDIdjMXDHDjXzL8bWPZipGzQWbv3tzImUBZpBVGt8WIzIOe5/ntIU3oY6GwoQNMxhlZPa6Cjd6Wwq95fZxnZ0cFPd'
    b'50lDn6Jz54N/M3QlWceWBl77/ACAtyZnwT6/mIi2pUSTl7Pw1qA+TrC7mH9lmFPda0wRIZG0MgDCkAgtnh6ljQO4hK93dtciQMgg'
    b'L65u3MsgxZUa9v4qpY0EW++VVhrS6sXNnKWR0GGMHDnCozvZadmM+o/pLf3IRke/n39bo6N50L9Eraylu7fUxi/qLc2f7i3Vj+0t'
    b'jZ/oLSFjP9Vbqj/TW/rAnY4MHfs3ssvJ2OuwuiYl4d/lI1UXZFnOtgK6P+A1mMG0L9dpwYUhsQmyOQlLgl82u7NkuO2Vo4M0Qyjr'
    b'D2LpE1QJPA04RLouHtDcJp3b8gkN9tlhbHMTYyCPgT4Sc4BQTRL05b2ZWe4Wh6BQZzgDGxoz2Q8XLi0YSx5U71cPjiwq3tnBWlOS'
    b'kH9U1mlxkPG5uklAD2EeGKf8mjgg1eNkGDhofZM/ameEjU4+j+OtcEindi3p534MXa7X4r4jPMhrZ1mbohP3nHz5cTJGH80H+orx'
    b'i/UDY6HHI2lUfrwblL8O2PQPKKbRk/WrOWt/71gEdurf6qyN9U931j6eQzQgotJRirG18iS6t6PKBZKhreuM5NZtoh66+0MGp5FC'
    b'ivhCS99pmfJ13IpUl9OIkRDCIsmRyodeN5GCqZfDw8AlGUtPARWtKUjqvD3jg3Ku1PhMX1iGSFZAPkMLIghSOkzgiibsbAZbpr3l'
    b'0/Qup4nRAfkU0CaA5qttMEP/X2mGO0giWr4vZ4KRvsWZ6cz7WXAuVJ8+kqV6JB9sYw/sNKdQwr1PbY1OsdJ9dc0/lp/Tcc++E1PE'
    b'fCeGeKeOaOvOFBFIoccnaP17vCHT9PiK7Mz3ZJuY7+QS7/QTFHJvbBN+z8+PzPH2xirv39nMlGe4GKr75jSluOm1BpOAvDueRJ50'
    b'ympOAk19WFKx+rra5xgSrrPmmT0aGl9vvNrCk/fNV4ax059rHiglqdEnCqoFbcrCoc7bPSM4cmVZ5b+NeXlZNuX6z0guypPkgo73'
    b'J6fFfHtDPzVp3j4z6ubbN3gw/VjD57v5KiOoJ3SQG0vuTyUhlyHbowWJe8c77Y4HrFZAkhbP3jLKL71evyZWJ79yZtxxdvUhWZOt'
    b'oMgd2TSaK7JUbCwnl9a6J3TbiEu/Xr9cl+W+wlzW3x9Iv0+EqhISH2fNGBLGjHS3B7R+yhIBjrQ8N/e1ZgqNaotFr35fp0ZGfljK'
    b'acdwvEUPsDx3udSXVwChQDyjYrOKk1/CtVbgnQyxt4IBUBfWSckhI1IkoBBzeswblJqAq9BdeykNEJfV4prRzC+S/phxgbqkvU3r'
    b'LSCfOpFOnrPgqdBRrmbSod7Jwzn5fBxLmQgBreQu7rK8lBVScbSl1BkSnWyaudkmmYMND8J2q11sKE2d9KBYu9c2/KDkbpswDEhD'
    b'IKGUGe9/lxrcX64Gy79eDdYfqQbrd1KD7SOpwfqPUIN3vadHumvFv1cN1s+rwbJ1jR4jEihASjVBARucSArMkPcdSlyPnghqrPcO'
    b'nLreSVFsSaga9kP6z9+QriHilsfqsrI4PxIGqd1fyGUjz9dG2kx+/bDKKr99x87d8x1miX0c5rG/pI7Wl6oja3kExegpza6DzPyz'
    b'vn5PN50//x0KpCZf6AyychWvBEitNNI4TnFsU20nJMcpWKT35LzNc9lqxH0rpxCDx2ukIJH/ZWLLS1988e+ip+6/i+q9/06rb6/X'
    b'83e/AwPZfCcce6ckoyvrxkB2BmTILDKjpR1j9PySFuz5hhn5+1XMEKPCE6boxu1fq8f4hYZdMBOedNEJRNxkuyMlt1rRys1DgB19'
    b'cUkmw/MaDfrF1nbKToKCjL69kd8uQirneZH5fpH1/sY2vbSHbrR402ECbq1rypTUy+XoYzBzx7Ia+e1GoFx6vlFgmgM+XAi77a1e'
    b'DTNrs4Qs19KZySOroy0YzhIAliPpMbunGIncn3+vr7/7crcXw1b6DC1SRkPHbqSpm8sx01m7IVsqp9uzvFJ4/JL8aScDt8TO441Z'
    b'nm+0zga3IQOzXPmD0Ly/wePJOi7dgEcHPM/tjeDmTw8KuLATujudkihTd+PK6fCVTT8Bsvv6FVKhttZkoftCnme9JUZ7D0alPmBE'
    b'22UeRqUmZeN1GfcmoebpNQA1BRSSLOvsDuPuVm5K0oRjnl14vb62IYerYexNG0bQ4XnYQq+nvIQWw6SwHGm9UHWcbN1sqUG7/nxj'
    b'Whs+KA/FXyPO99vwAQ748zPmHT0+s8rjM5cSryNa9RhtKaVSwwwlpnvuFARrsN0lRXWu8/onyy1buuuhw8j/rqgwMEhUxs5W8BOk'
    b'TkNaPmYrcASms8fr5/UdHJUYo9nxGgvjzH0BySBC9jrgbQqZyecX8ftb/OKWiZUPP0uNdZZakNAc8GSXEpb/15zfTetTJF0Tzn1z'
    b'oTGPVu7Sup80a5c8mRS4wcTuV8WbPufUvJHJ1CuJ4gz1VKCoB1rfQhs9L0Ed9X4JnJPHJVZ9u8RCPDtTw/YVDmo5FkGuN2ExeABO'
    b'h2opVtcz8lvaRBBbP0tWb4ZmhAuZ8UWm1mF4KrhSU2Tiqp8ymR1IEB1/ByHWhCNxOMOV4p/OUi1vV2Qbpe87dLe+nPRFMt3MIhRi'
    b'cTnvcvC1IT7hTFHemJIPbZqNY0iULKZ2SAFbO+MbIOtNOeSuwPVIFTnDbhhNEmQftLPThzToLhtBgtwnuw/6IBRygDVzOkk8OFi1'
    b'qPsGSV2Bo1eLuaNBG11IHUFXKB5ONcWMgBJysFvIMCk0kBcX2V3OX2dMLSgH23hsJbuMOF7BXiPIlLz2YPfNRgEyIoVMAJMBW2nV'
    b'7T52t53esppHVyVmSPSUjUjM3qnWc4qQ+dwHm0OSsDrZP1HktO9s7lWzu+88DukbSmtuZqiONQglty1rr1SP86LM6dVnGAYTt64A'
    b'xQ4lRrRt/SbttWw/nJZbAZPi8vbyBE7JoVhYoh+IUcJLVlthwAxRyUMGse6wG3LNBpUv4h+LzmCBoELpwx4Ww+U61HN2ZCB8lkcx'
    b'OOz2dySLwXJZZmaOI1lbIUBxWuecB4ARHart9SfEaABZOQSTBba3AfZNPkAKqaEcJulPQZFZLH0FkjXIkq1lhsRDigEa6Acr/2ud'
    b'U3grPDOGqDvnHEcVsQMeewRnS1h7DjRnlV+76SpZfOZyZBvspU5+iYaQEC1KHfs4OAtPq4aplxztahgcZ85DjOSvZpxMT5U148We'
    b'cHHvCOP0F7i5maYcNQepKJ4tmcgjVvrulGuSnVtb0kDNVS4UVZISdlNLTsjvbJJW86wE/By9Yzghu3GMjM69DPUByVA+1D4HA3g3'
    b'my8hyalGuXWCT1k+gbAVB7zUQNVIHUmnGidhc5FCuCWuzap39BPpDWvMKiuERpvdYap0eCVSYzSFGKoV+ogl0RGT/jzqhx4xLPWO'
    b'OYzTgDBamNPGtRECyQmjqkMhyStOVF/TES159l3HvJQLDMOYatgWPRoz7D9zd4DAHKpw9ltua2igAStsJzSfRyXtqdXYOyA6A9vc'
    b'B/SSfa/QQH3oefsMxbecdEfBfes1RKuibfFgjyhZA1HWtXcNWaImh7DUeTTQZrCSosMrKfC4CrIzdEYKMIN2VBIRl26N/E+ooMGw'
    b'Sspu5gPqNE2ihxJeX0c9LoDSyTMwwwbm0V8vCTqhZCdjYYAa4t/fuMcTVWKpqtI/Tyo6lsOHJJbZ0oTBfpnAFuDwu7CBPcg+/XIy'
    b'3IY1lKgOV194SuQns4teJggCmmW9clJg8m2ItRwbhSjCuYp49qO/ulmS4VgdFBhl+zSoCYdhBHORa5DxFkekkI+qRy4LR1NbYLg7'
    b'M4OEkRli/dPR16Bi1c8eodPDA0NyxdOIEDETPWaEtmFl7rTqPrluadEUE7PcIWAYk7Pymk1sqClC6RG6TZrHDlgN6crmI+i9dTRV'
    b'BbgFR6gXmHnS148iSnmRXJCuyMdd1Acy4LIeloo8TQUvZVLSdUK7OT39RQ5LS4Al1SpJxe2+Am5vAqd/uFYzJo7Z9r7pVI9BZ+yw'
    b'YnjXClSyJ+BIMxmNt/Yg9hmqS1JHJZ2N7hTatc+2B2w05167YNrEDRUJmuGYkCznWoZv21R623fMMH4tRZYRG42GwhJ5q0LBj2s4'
    b'Mz1MGURem+m2dVzUXTpakse9z853MFXS5O68mO4wjukUHOPSHaOZ6eqhOSTiEr9x7eSEsJ0MZ4mNzHBdSEbzOgak4BnrVAyfFwYN'
    b'90CqvWujo8KYMqvQw3eOfkB4n2voeA68VH4jqXvFMy2SKJP2XUU0I3ZSj6IAwpMCDfr4xGgwe7lo9rWAsBp8UR5GgfcZwF/4rglJ'
    b'3ucN1DHxjFyW43FI3cs7oMARGznkKssD9IQBtkOLQWkiu19qrOA49vzSPsYEUGFQIbOTsKCQ8XNn13CuWh3ScMdysHYQ73uMp50c'
    b'DARTPOVH1MJLeUEMGfNJWeaZQpxNr8pxROUuYfzqKUBtAz44nMDcUNSwTOPycb7mhlZrzo1sB/hPbSX8cNfewhEvQQ9yE4o8nOKe'
    b'cyh8eFbk5njXCz5oo06gBXISh0rPNYAk7Ul+JQaBpn77QX2e03/TMaUEZF7A7x/TiUTVsedXHdO+oNdHG582gL9ybuV5eKSgOEuu'
    b'+h6eqqFbQTIwYlcVUjaHAhFfZsYzpigu41rD5DM9acqTGvTO8bsLF5hYqvh5Znw3zNLmw+xmnlEC/Zdjw6UpZHGm11bYcAjmgdvm'
    b'K4JQZDthlc/RnM8b7N81fpvp2zvGcXMQJ4jnIOrG2sL/DON8jc1EYylmCRZuuqwYvNBW2FNYGMidKaToYT0ZPJNwmffZbJLvzdmK'
    b'wIBLprXmLh1stlxEeZ0exZrrpo2WAAVRGjpJXrXk3vmKdGZxpaa7cdaXlmwm4J7nUGt9JVDmFDU4rsC4hbMvpygT/zuxerU8BjXW'
    b'eWJO7Z9crbJOyFloBPQYRiZfksCZmleqiqzG8hIKQMTq8Dnrs4B2u456iDWZ/3E0AUMRceJr8PpKShwMjH9CKlUHorhAmUaQ6rMd'
    b'gl3clOKuITOUNACh+9CIDQBs07XnpOdoeGm4wiwItwEAHCx1w68Ypgw6bEX/0rymRqwiI60yw83rUMvLg/MBktiDRd3A6j0nlCgA'
    b'OAPybwZBml874vPnkSqqUlsRSkwPIW9tbZCRXWR6yFCg7DQPDdZNJrHnE3vqBBHW1oNQ32iPAJZVah0MbOCmPbduQyYLqNdyJBAw'
    b'4Y4IY2EoJ3ozYP84YwNQpfucLDLunRSO9w1sgyMuqk6XjG7dn9G2m8wl737cOV/RxihcxIH4DWAeMP/S1xFiibRuaq79Mk3UgrNn'
    b'ApFMqQZEcfcaokmAtkgCpWOKOjpVYZ99AsAq9B80dZrTqRhC9y7nZvso9WUpy+knj8ofUpg8NOv21Azz6A6FQR+ChKTANO71ZsUH'
    b'iHlUywvpkKg/ABccw6HP2DeJUHSFaEvIFDRmV7helCEkX9RDLcpmym7ZYjAzlOe2oNqFHE8CfKfZtYQ9wSGvkbIji6qAv3qOz5wa'
    b'2WFpfPdgPGKW3V0O82WMZ92m6fMxemAok/OpGcAnMRoiarfFUopkmfPFsc9gFcf8WulMcVaqDspEXuWmDM7EPtJIA27ME5tGSSLl'
    b'aKlXzFTFv1Mw8V52Sz3mYmxCpOGQcZJvg/p+TmGMmE9WmWIaE3nRlRL3eVzKDWrV6X2t/Wat7jNhZKZkUOTK5RyhUzLzoMfu04cR'
    b'UC6Cdq6DU4kkpPSyzIGnSx0SrUdHw8QoMd2MhJeE6VXgbZZuDmgLFgTAwqjrqhswhglkwymv6fqVo3IqwiDUJeWtHwWgQJakbI/8'
    b'9aASbbj6clUV4M8DBb1OzkBKviiK25dRSVg2xNvgg1O2HhWynfqvM6LmvjqYDqkswN2z5BuyfJezT/QidW9tkpMQ04siYUZC1Iul'
    b'Z2N0uIEMR7mWZukVWaZpqAjJ6Ig8ES3nGJ5JfckA0PmTvCOzzCazZhdQiRaFnr0kiaKF9mG5bKacYxKWDLGzd9BK1oE0+mkgUihc'
    b'wALlMxlOoidXSwJ6NHXBV8vJMfSWdJYDtCEzrFfVxwAw6UClyKlnYEFuodmvjV9SSB3EoQAItCGirtcG4jjV5lbFlLZ+bDcEJ3ZQ'
    b'fhDuvKfhKTBAmSiF5nAaL1sSlmQv8g/AJVpIyhymGgZN65vZddUXQMEWlY8MKL+8imjaRT+LcmpBSRQfCGyVAXJiMWSJG8KOUEyN'
    b'PafXiUxCD1+RXNMONiLwPBLyEoOdN04ubELDnXEFTHKEdFa3MzGih/hvm+2xzlg/KVXdELOsYr8y7ViW97rGfFlh0cWc7dpY+06P'
    b'ylFfWlJGc/WrLq8/DnxRT68xMjt3hW9RzK7PS6LREriAQjfkAQuSKtwkII9FJUAgGHImJWrZm6SOrhLhG3p0c6zlpvY4gWXAZ4AB'
    b'K1fJs1gtaN9mOXkqbabPDmsiFeqht9ZdGz88cYeNaKAdIm9LL8HA0T2xGnexHPnHfHla3Eko+nFsaeB4e3vkMogoQCePiLWTuNiN'
    b'yOKcRYAZErcafYaMZdHxBSTQ4iTKk5Cf2dzZt5OoKyIt5ySSvdssYjmnSt9XMJA8PW6QlQb7uQsUfhGTafY+toGN6hSE67ywE9ae'
    b'AXLjclu2hHg64sBS5bXZczvnWpPhlvu7975nqYonI4EvDnygQ7chO0CEGlhAXE55hVdds2e2srtzwqJNRj7V6QEvi9YJIbUn64g7'
    b'obVMW/dEN6uGilWQ5zlLn2S5J/SuMeuJbCA17hozuwkLCRrRerGKuKYQ2w8fIk5SptLpmy3AGIzcKga8MwUhM1FxDFOrt+zO9PCf'
    b'Rs48hxvHTqRcIJvvp1qNvzZKVMBA/1Ub1XNss0R/lxgWNs3lJH09zvpUa8IayaNm3CBwMhK7mOJIIoaYoriY2oIRitHge43s2nIn'
    b'tP17XfZaRz9DYhZj+hArvYENdo9CxpWqf6bt6hx4/QqMDOmK3y3CK+7sWa5dKxh1LKSIMjAmP+17zsRbSgFbJ0KBg3lECW5PL5C1'
    b'lp+ezVjE0ZOOhfzWQwmeUfpetpAurBCKRUiMi3ABeIjdpTzHEZLqDpx35disQlCXiqVWCIlCB2tGOkKCmm+ENGcFHl/QCty/wAJQ'
    b'pEE1zxeKy2HGxnAhiR1O1Ic/bS1lzjxj0keZNM04NtWSLb2dLBH0Lpzg6CeSxgDJOsIrqOTqGHGfj00pnZghgmNO1aLACideOkZE'
    b'0T8hXT+HKoNGZ/pZP6pnWiSwos3IQkTOYRoBiUpk/ifCfSayatvo48snJ//2BWZLLKpaoxzAM22QZDfdF9WaD4ruuuPAnlpOncdT'
    b'hHPiukXTYYluymVYXeQ/oE3J5kJWOuiOOlsSW3PC4qzru7rcyPWYfx1Hq4s4K1A31a5zNqDYuQdBXFN3F2OAaW90HJ6V/Ixg+szs'
    b'oc6dI5inQqpIPZ1qnwLD1n3onBVYSrHI4+TzMOMSKcsIWqGP3kg6uk7gvkkNOEhDKwEeYFGhObmcLhUcgsVGW96qzHE1zdEkmVq6'
    b'Uj3VspMBtZKnQCFGG3JqeQAxvBTtR0QOXT9VPIzVLJ66Ymdun7XTcT5L7AzEZVMo7q9YuTkLEZEw3Y1kI8pzhNgtJpJCl15e3fPm'
    b'3YpIoJo9moZmqdKS0e2lvE0GKePA1H6CGIYUzHVm400b/zdoHykHHvl8Y79dAyDn4xMUwB9v4ATdv2KpJz0AtcIeJaHX65erGeMQ'
    b'aS6U6Th1Ru0daWXZud4DYzs3rYMOVhg2ZzCZC3btFm23Osbz1ME2I6ZRlAdJ+fwEGfb7J/DRHp+wKtf9DaB0cG1SNc7nGQtjbkF5'
    b'18DWvX2i3j/xGoNYAoYMVeXy08d5MNVd2tVNnY0nJprPO8V+He996BA6gSFkXNObVBlPJz8IkXdkg0UABShgJKcJLh/XGOvtGrO9'
    b'XQO8+eMahvG/XYNlgdQh0S0Zi/B6/YTN13kg6HLLKFPOgKAzk0YqOFf3HRYcprUEFBDeV3KN5p629XhJMFyGNVmPSCsv8I+Sl3nh'
    b'UEB2F0+woWdk8C3VfKUMDSYnJbZC0Twv0djlSnY+WQyfieEJGBTjmnJBFz2uYcELI8Tpg5hn87J0bT1FARJelcJuDXiBjIqUrpGw'
    b'9SjdklFsPk9XKmeBnCNrNk/i+fF92k+MjWM628du9+8ront834oM9C7IgXVjiyraZIcpg6/IuMkBl4FqV/JG8qm1Sz7Wkgzb4wP0'
    b'AgNxYuapvaYvmYFLK9946XWGz4zNAepunO4PEoCK2IvnYQkee7pADyDfpQU9xm6G+yEj0I9I3F4isRWitu3d1Ntm4lZa3Bx9mnG2'
    b'Scqs5Vl4rYQigcKtlUsoOjeTHYqPULxdw6bo0eeePcmJVEglNRKKXoBCKh4XGe8PZR3HCRDGnkdMGqMa4O45ueNG1tRAa/aGqQXL'
    b'7FyuSDeKhnH5duTLyhEbEofEVi4lVPsf1yMsbxABeM8M+bsKOtphE+b6Vcpb6ZSUH9cz8yZtsOWlO37AQl3GMWxHjhoW7nVHXsCg'
    b'12RObzSzvEVnDvQOwHJ9ew00p9SChsqnajHYDJmAfFLDJMD0VM4rgyIsgP5kTjwX/H6N/v6V8fjKq5+t+nxw+ayJ0NBX+VM1Ghft'
    b'bI/4GQ++OE9zW/dX21IsiqACAuR+DqLXvQPNShRyB2qOMaQZWoXHV0yN379CF+b9K1aW7EalMYPZgk/oLiEU2RekF0Mmr74d5Gxm'
    b'CrFeejqsW58brAge/Rkw7vGJwZ0Zpma5TYIN6fkzMijPn5nj7SLyW58/s94/ISl7/IwhUDp0Kdrx5lLFJNYkzYMX1K92AePeyeEO'
    b'4yVMotvcDqAOiKKiFG8ZMjxdq1AOOCzFhBOTTMn3ag5oRKlsxTH5C2ekpzDw5f0D9e0Dw4Klkry60u3E5gZkd0fV4vH3cf/75Sf1'
    b'GfQnMG5ZHs1Tcg2bAc5mB6gbZJ4UiClRXEHSEJOyaoCguvzW5Ih+YM6G3RuXmqRpiKTw3gdRQbqFhoIDoJC/VEgwzhKyK01E5cM/'
    b'oGjKLHNhTvkxptU4yj19htqE0Em6frq0N44/VGTJUxKoTV8ARXYrpB1wkrRIPlqTiXYU0NsRdpLUskopH3og+Q9wn0ebC8i8RePg'
    b'chJ4ZB2QeQKEYNewIwWwlKLWwWjQyif7Fu0ZmLe5rN/RA2nC9UTDQ0AODMXx+BkYMCamhlr+ha5KTAxuq5wAIcMzAtqsXNg9+JKY'
    b'6XLKadLvfGv30+BXAHVh3lcU2PDurTZ94grytlJm4DVvQLv0+0A7qOSWx+zFaziOvcCDmlrb5ok1y+tac9SZlPh6ZUEeyaVkRn0D'
    b'uGFjnP4GgZpgROgDDYgGGqttrz8jLfevowkf35esPL7fx+P75naRMKinoKMDkulXp6xzaF0rc+sda4kNp4tLar6dyB6alz2aRw19'
    b'GSaZuPAggxnrbaSzpyHneYVZn1fY+XmF3Z9XYP/pUUzTkR1oNuvRsBgxeg3wGQhND66nSnqyMR2dSkCxmto8DT+NEdq5BaqnvL8R'
    b'NPkx57Ebtwn5qmaZ/N7f/j7uf78ltJzVRx4jlabAAQB/nSEptAhNasLtYEdoXogBU8YkXGv2SsuyXt2dvD9nUzFRAD0dhmM2EyrD'
    b'2XoQx0Brl4PVzXoUdJgN+XYsKjH2ODV//k6xqHgeCSaZDpB9ePVZyoacD0X0fRw3HcZEMvE0J0hRMHX9OGXQNOmZHcdptpUEoQzW'
    b'PMoD2Db31PZVNZD/waSrCKIKIKsDOQfwZCXc+sKJUPsuMYoTKcHLygHlMG8dxD2JiHS8IgqVgSZ3b13LUPpwvE82NL3c051fgJ8Z'
    b'zIjkdqRdkm8iLV95j6CNsqYdiGxPqQCTUnN4N1ZfbcNRX4bgho8KDOppKMmMWMcKHZwWPJW6F8cnoARIFJNEagdAQdaeTM46fXE0'
    b'Bayr7IpPBcRh5nq8YF0zGzL4ysAN60+LHqD89gFzjDNAv2hIHtatD7ulS6s1MUJ7nVpk5IzckXxb6BLvHbG666XrKaOQLD9ejGEc'
    b'WmCnEoXcTL9JjhgMY6BzncbcJ4NXyU3mEh2PRmgo73yP0PKAW2BILKdBOsubL3QNXP7LMkc3eaBkhGaZvNm4ktN0t+hJTzMgObjV'
    b'PfAxKaKyq00MbUIwDi2WwwcAngGwBHeY77ne6NjlDJLjcTfZVhwwnRedQKzghs9jRQoYxxZFJfRNYGI4DRPXzCirTveIjocuPa++'
    b'pG59EMvB1ciVgblkMK4QHJowPfI6lN6ULvfyJm/zCRR2acPGSYNnlBPdFCuUPy0BGOvj/cJcQktDOd4v3sLYybEYyMyGMYxy9rwy'
    b'g+TxgnGK3CBVv+L9cRZPUaBW1B6m3tr9ybUX15OeL7Shv1FI8SZSq9keLE2HwaAA43jhtOJk6ye7/AZfAqkMui3ymXGcaa0JPnby'
    b'DXIMh6cPMMW9Gbh2XLa40m+f4H8IY1z3NMPgbxg3jIyHbt8JviDPw33Kt/HEIApK8R4Ys8+dOaHrwt+1mhTxlR09F2D+aGE4483g'
    b'JAXTSw0h9sQmD1LTOgFuhgxh1eAhnyadC+zRBUkZmMIYN7jq4yU4xMfH8djAp01IEU7MCwW4nD4ng7duQPKzcpp8UjJ79rqm+W/G'
    b'JhBzdQreWlopygOWBK600WTv12+ARgaYoxND8JpRzh64WFZxE/14CRaDna0fj46XsNgbzs1Ok/gzqTyKRxLAJUhGePqdhjW9Motl'
    b'c6yt1t44PwHVlqebAxVn3aJ61uVOH7hzXTVqeQC1Ya6TwdmOUIKnH6pL+p+u1D9wCQDSI0X+hSjKqpnHopO12yXgqkC1V8vG/7r3'
    b'afKhl495R/VgdbMhcXoMY2L6EjwnkeInbliDO4kGwYI7qqNDm0IKeSSkn7b/L3+w4ry97IrOb/UeaFQE3U0FCWkREmBzLU924bp1'
    b'U80jMFMAuH/d0Vxm9xOBfukXaN/VGLb9mI2aCExKO92nFHIoyu5xofjlSiAN01OyOYx9EFEY0pu+np0CPGe1IEkYQMscKRNgMbOM'
    b'C6hVwKdMBzECKGYlFOV7Ocp6DVndjQ/1ggf1yOdLjw4ycHMEWwI4BiAvp2hkINQ1/VpMDC1EPCFeJKCZSnVSuiODX3BuVFp1cM9w'
    b'AK8u1sqMdW2m0zWaMShkSKQ08w75KXjlHLP5gvYT7uUebWN0T2prUN49JIrcMix/45Ioo3BuUZOzvAs+2gbtGjKFNdbOLO+FqaTD'
    b's80QmwcDpidAoWwW76CKZJAXxv9QKkynuYk8IIhCeTPEouXUZPGrM0e+RFqFSQLZGg3CH2FAWkZQeoQijeuBQSgnr0I5UeLJvkb0'
    b'QbWCkQPpJFEGOZbmmBTDrQDDNys2TjS6yfbTS9fDT8nT4eetXY5JpUl5gvk/QYgOHnXF4fgMwpCOw5CdPAdXg66/2rrbk2F+P9Dr'
    b'2vathtSaB630foEPcnCExHnQKk0zdeSXIcYOeJgVFaqdqNOpCIdF9F4um3Qm597N9ra8Ccy33S9Gbr3Sh0ozWrvaxTau8ayh5Axz'
    b'A9yq7H5FKY0icImJKHSQQYo10ktIKYcCpUveKJ2tBL6n9bC0kEGd4mYQnMuqGvxaO1vLJYOsEtThNRQb4L+sBalHcemRNsXxvK8I'
    b'pXbrPUvHVyk4S2ivS34UJ8j0Ssry1Xcov6MAZbpgTfersPPLNrmAcj26ibkoMDLsk+Ct1C/LYdzAVdRhKM4HjSBAH1FLlKDkT4L7'
    b'lN7coa4w0no8QyzkEBUAWUAprrbEhgT2cYlOt9T277YljuvPn4Vaoehn+cOuRf+zEcN+Dqjlf7Zhyr9JxUC0tQJ/TJ+ipHiHmaZm'
    b'UQ+dcQOaKjVfQqi7wynGMdOSiBXoVQwzXQYQRlyGWbtEn0m/mh7J/VmK5HTbgi3ZOKAntMbVAVVjgh8tVJkmh95OVw34YT23A2aK'
    b'eS+y0rSVzkMHkKxNra7T9rigODaQSUiw8bRSENyhRCVXOBCy7+sUQqBC2oc7aVqhvNO/fkwxDL2A0I98T0ioSrnsLHOvtXY5Hdcb'
    b'PhM9nOcZvGu/g6/qYQVtouIySKRjIiWa0mjAq+vpu5GcUhx0UOb2OpfR895zJ6V77oQCXvPpk2SngY0U5zNYNNFtKg4x7qfZne0W'
    b'O00XzGweHrHThr1yLnFLJtBN1rHCp3tKvjoB78XzoCiP9byiJ4yJcZedbinMveyFY9jZaNAUMB5fqskGKCk6Mfee7imr2s4dn8Aj'
    b'2/J6+7h6qq3/TFZlvaAJjDAI42m9dK3LagQftrWrooDaYX0wsDBdRWleAHPQ3zrXnkghSpcZAY3rG72tWlNJvlxaizboaZnxMHIF'
    b'IHTe3sSsQ/RpQScGvvlooEXbHCCfk1yRfyHF7L3T1l5VcCb7mvvWLFOcb6yTTpL5r1HnJwhK5WqUkzCDeYo2ZnhFDN3ghxaklVHV'
    b'nDapBeZRy7i8Awa8uh6/XW1whYkFtYYnz77R/IHsr8tx1sM1bykymgX2RNbRj7Q1vS3qXYFNBFsjGQadeR3PDQvV7hc0Af9GnpCD'
    b'Z7BRlaj35E4sQUPbXXf6ZB90sEyPXHgbWixbgAwgQmN/eowbwUBTuqne0V8ZRFaG1b/yqy0GlKnE/vLEER0d8n1icVC6JF9O2enx'
    b'GtRuAlDOePhDSSUjlIxA5JW85wfSFa13xjnQrXcI2gDGWpfIFb3fnsNDQeROyvBq6IIoC2oI954ayy+lH9ES6d0G4Qhtmik4HqoP'
    b'8miHGYnpEIytP+aUDhGCMM/5mGzKGkKUESWoTZa2OAMgwgvgYkAIeo8WLZaZf2ji/M+/a+L8z58xcY6kzcE5AT0tvUSHF964w+iC'
    b'cJNnNCXVu/6t9A901tGZxAoMtXGIuvUE01xRaOE78I+CqVnRFZrsSQjGpy2XdRHKLAIZXOfA4OEwLc9n52QjlllgNOuxXziPhpJ7'
    b'kUUQxCVHPoA+24zai7SOwT/wzvdJDFlQMDuto1fhwbKV9RpwgS8JftiJaUA41ai9lyhYyZ8hfJmehKZWoettgp6TwTRWiQwi8OrN'
    b'GTBU7KCXI8pbFOhaPzGDFOaC/jDy0lmWWX4VfJBXwV9B5LRBPytChmJtCGFpTeYH0Ds9/Wn/mou0ZGpB1KajR4ubNK4nTIoBlZrj'
    b'Bk5Rw0iPUKklpJ46kBmXGn4kYzDWHKcQS4scNzsvlICRd3hSBtutJ2dPgsvCynk0r/Z0VHiDB9NDd3MZtzUT1XYnzSe2hyM0bLax'
    b'f0QSUwolA+g9yEiCHXcELAE9pS/9g9LqCZLlHXXX0fB8whYTg2m9rTxxcuoWHI4+ryosmtU7BC2MYIifIyGLjQGSc5lzPWFtKSCx'
    b'3UU3dyzJJ6TCc6xy8r7KKwnSaXmJjiZ6YiGCi6wphBQSytDLNjiOaqFrYdJxnObTLDFww8Fe1VMwBUWjXV0nO0KiaMdgAxsgCd/P'
    b'C7LkbRnHbMOvRe/lCVWpCqTuUbWFqpIQIsCjeoGe1hvhCSWWRZbg9FDjLbMph9pAPhSZv7P/pJugAfrf9e8AYqkqknIMFtoNGCQF'
    b'kMkquRLu5jut+1tHQJjWwUN4g9qWlzFBDgdfAcVThpEPT4rZvCb4aZv7bMWsqv75tA36EGi43dG4otPySQ/HTJlAyJLRpZGw+oAp'
    b'0izeaLYuRi0aB4YfCHpjqFfQ8JRj8xb9XTv8UyihoCqj3emgH8md5HZwO9fL/yYc/D5b7v7Z1N4kLX8Ytbcu/n2ovUf7ONTeff36'
    b'1N6GDPwYEw4YYPX5CQfyRJIT5Jn/A0QvlDXIDjA+ecYFoHR1UA06dlNkGgFqMppMH8FHakkmxYc3ZRt6qmMAhccKFZlpzGjNTxrp'
    b'azIXxE/2euLkQoDSfahwXjbmh+jSqwrZmv1gv93m7HTAA2C3toPZuiFE6ENep6Xil9CK3mn0N5KIf2y1+I1asK2HFvTLb1JJS9a4'
    b'fIFapEXqy9UiLby95Nb/04vvehHC5JtepH78C+nF9sd68a4K611LPvViKm96EdfzoRdz/1a9SFrjZ+vF7z4IxhVl6X0wO2D/Iory'
    b'y/Qi1KY3vQjg8+4u2g2RN6vZawRGEP94Yzze+EJVahyJd9UJQeZDt+67JvXff77xuz5o8ymJCjhHL60cGjNqTYS8/ng6RM1zY/4w'
    b'b6/RVBBQ0b5ytddR8oL/50wfIKtv05SPHCriZ+rs2meBdG+ZbrN0DU54XAOt87iGc2uda3yR1m5/orUH+fEEotr5DR5a3CUeejN4'
    b'ue6cfx/M3V1PtZ6/i1r/mhspf+h3Y64fN2LE8rcbsZa91438VaPwMgM05b5MhAFPL83/G2/5ZSLcKNxVvJF/3VU8RuGm4r/cvcYo'
    b'vIxAkDRdRuInGQXugYIqFYyv8p7/7dPBvnEY2Pfzlb1H8oP4yv+E8WBG/vXfeLBfezzYbzzYbGxeWqNhEJ1fc17YTX+FWIPRgzl8'
    b'+1mENRM2iXaGQUNjeqALqBwvuQQ13NtrgPaZafRObz0N1JGaN85Z3/3tz7ZtgJdoJDzbxiBqpOHyiGtdtDmla0DS8ysrP79iBO7k'
    b'Y1KvMQ0bUhEaaaVWbtMeSg4ovpSldnB6/wl9UfD4a89HnGvgC8XnaMO1bDjYEnjEbOMqqLbvQyQAP12BEL2fPZQIpYFi3tc0K/iM'
    b'jT4zqASeV6FX/3EVI4y9X4WHklwCspSO+JJ5uF+s6t81u+HdbqPYwIVfo9gYLXWfvBbNcm7eJh2TfNMn0udmzVq9xJydbmC4HA3e'
    b'95FAAWjXmlQwBNfcMHA5OeDrrUPqwoK106XQ6GjbPqhbnzJWbeZv12sfHr8wy/MX2IX7L8z1/AXg3PdfWOvtF3Z9/oI1mfymvP+x'
    b'JtPR7/lLTKbbvzOZzvR8DncKg1q2Y/O7MfFSSZ9xKqrx2jTvgbRqDqPfweRFoc7tmAVwKQAitzduo7tGeDWMMWegSFByDnDkfewj'
    b'4Ju+nRoOBO2K1kxHCLni96A2q0m3POP3bm/8hRFqjhbpPcY+AietjqGt1kHV8GBqi6c//yJ6LzBVEcVE9P54besPwicIuYzpB1A4'
    b'yPeL6ebxCYr390+Y+L8+camHPl38NzxEaC1XD9anzAYHTRodNBjPYMg2XJY72d6tmjPzN1a6lFiStB36ssbYSxrAD0oEqAo8Ghed'
    b'MP3XIOGDj9q03v0KerzHFWzOz/0KnPb7TdjjghcvuZUDODLyuzFWOi3vtzfe2k+CnlCGXSpJkZ9DfrVaVTFXXi2Gy+FeyCcN3lgp'
    b'BeBQy0MEcuDwDgUJBpS3QGSJTxw/jw8AAg4K3tHHhVaEXSQYUQzVA9uctPVy+jBbbhkY6UofVm1U/kkOfDnDWQxbhRtBr+Jp/QQ3'
    b'qSsHIgIFBjUyUPN9BfQb52Plna8UXh5GzniNUKTBCwLMXA7TOP0SOiWjXYM6mANC71jeBwQHLQ2QgHQgsBtgTg9GITYXUhiprXJA'
    b'3rCF0eW4rrCQs8IcgHQmGTFFdaWg6nOkLAjD6fAxo4MmRAeBPS7U99xyZ5w3sQEY1DkGjNFHPuAL7ThcgTG/wMQI4Mt2elYmgwMF'
    b'AWLfHJOPJlklH+5tmQ3jOyDpVW8eX44wE71kAwnnjtlz0I9Vx81LhOgil2HLp4wCxVT11jRECAx9twk65YhQwTcBSX+Yk/GoaMWp'
    b'Z6wQ3T9GBFmPBIHW5HDHGDODq0K3EnSiNoOBVmCA9eVIEGB9dv6khIynl3aYS4Iq437mjg5Y5IXIRHo+QvBujUQwsOY12iVBqNkz'
    b'RsDIX4zEj/67I0HI/2Kw6ZVnpNeB2WQX2V+GIshYrfohnmsMXFqgaA8wUp+nR64cYCQNjAzd6iukBkmDSisGVQK3ovMUGqnj4IL+'
    b'LIySKYfVAG524xWs16CZbRMUnWwRKWKwE3KUc0gRzfbTOP9CiioM8S05g/WA0NrI06MNY9icYdML+5a8SGFtM6y9CGX4/obqAjRH'
    b'e1X0Ry+w68nRssah162VJAcNNW49Iw/LUVZTETX4QouxkTTo3RpM5q9BQUxYGvKfcznaamgXoIs1s4+sWXvsIEZKF1JrkoNZ0UlN'
    b'3MJQMsaozKOd4JLT59ZrjiUgI9mDOec1UYgmteMY4zvJZHSA3OOQZRSwi/rnDDhGiVfpJYDY59WIOQd9UKtd+kpSX3iqSHOzzgy5'
    b'LHlfblhyKpB8iR8zIPTOCN426GOkpYFfezsV5KHWj8z8mItAppLyrOUikAEgT3dwdRSd6SwEG8rFGfLHIMBMP0QExjAO670iB2ce'
    b'tC4PwLhIP4kWhcFiD/LbewR8hK4h++toIZOSYxp/hvvYw/g6MC3dSRuQQTqqpJHou75cohSDPGHP7Ewy8WCHk7MhPh0l2kJgqePs'
    b'B+2ltUYA3nKUuM15kLZddPzlEFL8zFbdhk9r/EgMynP72aCO1EYlzyEjtQzTAiPv8EjrTHLUcnBFmYzCnM2YA3twk1FFsBi29GqY'
    b'G2b1SxCCWoGF4QMM6z4KkS5uedWBSjULCj8xTagjRJJpwx1w4T7qTxdpTOUbB4pIo+Vmq45AdsCCTPq7gm4Y0ug0jSrL/GTZ7hmS'
    b'BeVmhw42xzouY8ee0h8xdJJZbDISOBvXdEhkg3dGSxcGXDclWxCmD03HIBtW4Sg6CGZheOkvWDgSPvvhe2DHfD5m3Vdnfx/uKjZa'
    b'f6BK1nK4x2RON/dZHXI68KCliJiv4mTAJpYMMc440Mfi0ibKsfYvSSxRDTZYfb0an3wCO2I5GUvQwxG0qc8SaPJyoRplWKzLxhtA'
    b'bLANfn6NecbeqLJ8SGf457SYD9pMenh+dK8vz4KgMGi5OIoykSeSo0jLTT1+HgWMweAbl2XE0tRXil4Dd/QgOsW5amGm6W5YNfqP'
    b'sNI0JipwDai01hNyvgltyxWoQkUuX2+/ynwVn7QHLJyeBuY01DRe0Z08bxrH8zycWwzPo0eg92t8ECoIKv12rHaB8bDDy3astlTU'
    b'1d7r1cHHT0cb8QKW3Y9FtiniRjp+CC9tLxaMdKeT04j3xwu4zRuSi+kdZ0Y+Y51EO7bAMjb01dH1MI5YbXgFag71V60HWiGfU165'
    b'Y1ewmo7SN5M8aGrZvd0S/CQ/POAlXNPhjxAKSDcUyTnmIndAxXiSodo2cOYgJybtrufpQf1SvFd/bLzkGJDRgxhFTzVfc/qwkRRH'
    b'ztQXn+M48svTY7gCQfhF+ZhpzOtwBcxXsMCErx70frh6mDqZ0n0FdJOU2T5EptWo2Rep74vZtKDtGeF+OXoUGXBCrlBhMk8krege'
    b'IFSAJLxC1rVCZKDSphsrnQyrtp6KfEwatDExWmGZxBhGuHAXCwS+7UJk6+9MMJ0XJBvUPg0DuV/KLoMinn1d2WXQ7fQ+5EuomKCE'
    b'IZ2XUMHJtNA0x6hucqHJMemoN8YY0u8T08CJlDPzap2U3tRbowPWhpuEHLImtFmVFmLHqkoF1nXErhAbYZhTqDt5xvQIc4yuzIP8'
    b'UZdDmuOsFcd5eJlnDqo+xVBxeXCUUYKHaeIqpBFNrSwmR7aWq7+OpkhiBZ/REZ2UOvcQxpw5yoWTRghzeYHN0qXRSm5ymN3xCqJb'
    b'06nklRlg0C7mP6lhS5ucpAfNfezuGUJCdoipdv24fDD+c2E3wZK6QX/WyIfnzyBDcJuMg/Slkk1yl9GRZzJRc4GKtnYbTYRr3oOz'
    b'XUIHNZoOSXzFiOFhDRiHGMkGDWdoeVq9iEsJuJn81A4fghxcaz2sh+mPpSQe9DZBE7pK1wIN36clHYJXhZYzUPxoMurb0NLkY1Qn'
    b'tK4+pM5mNpOAlzY8nh7Dym3o/Yk9mEe/YniXxR7y8NBF5rcgYHTO00Hf+41QPzs3PIXzBhmFk1QyjAuWO+QmykUVnnVXUwiYTaZ2'
    b'b3UaTds+hsQaOAdcBiuG4xgFAlzfTIDsR5wgyCHaz1cKBLag1IKG20kzmKLdnX+mekqNdvRwbyMFQi/gK9deGdaY6oEIVRsIDtHF'
    b'NUaFwXvthWmS+WUKebriW0JxOPLK8easGWdaqvNKhyS63ucpL9BJJjlZUcWgu4meLCYdH8zMMKbJnK4xORn6NppO95E2RfTVKI+O'
    b'tDGAXaHEDpIllpG6OR3Q5aqfDUgichAgGEXbgr2yz+DjmwyOS8zoWSduhaEFVpRQX8iq7JQPl0KWPAqrPjFiGM3C7jbtbB7hmvIr'
    b'Zdlqe6XGoyhRIZWCizA4wxt8OKTUTtLWh57FBCGGGBZavwN/NJ6vqa7QqjV82o6NUlw27yOviA+WBViW6j42FAU9mR59dBdRwKau'
    b'sEPWBgKqT6WTK8kUh2NcqEmaNIzEN/VgLodSC76hGbMUK2xUndbZdOZf8HcIlOa8wGE+JmJdozdtyCBdLMdYFoZdAWgYx79ixBpt'
    b'ndfAnudlIQ9/XNZYgtAUq1yEbSQB5UwPH7ZjCRBLJjE6ol1kCRCfwBl1EmdMKLSp4Gtco9IgWZJ+cwUIaSHTyRV89eNfScFKdcj8'
    b'nZQHDViV1r9xAy/lEvUYcGV0dI2Y20FFBoK9oJMH66Hwv/eTziDp5ZGrRezbGpR77DvTwiAYdbWD28b2YM9TDGGEuJ6eZ6cD8Dkd'
    b'GRe9H3ecxZQkXUPcIfpZDExaJ49RpMekxfvlN5EYYlThOs438aK8jr7KZdIYBrHb5Xs3sjCzjCutwQithf6/ODGyperDpUMyLP8H'
    b'e389GQzdXz+EWtSp54BwdbWTT9UHYANauV/pCkiwtp8DkxTjSww6R9ra5AgUG6p9zBn1Q4aR14thhUlPxkV3KRjC0mzdYsdlkraB'
    b'p+2q8hQ94/JRt6Y+CnGUhDlfKYiWjDfqykDAZQP84dXAPo4LzuIzksdlpqPfFV3kGAmhsz7JykW9+5PNP+vdS4jdeFItdepjd6tP'
    b'f9XCjlAozcaVQvm3fZi2A46Zu9W9sOpJMaZqbM9lmbHiGAxIrPLJthoH0lgXoQAt5cx/7BejGNul41+u4QeDesw8VI2OZ2XgbRlX'
    b'KoG8Mb0Q48rFFzgPFwOtj/HR0suuzBiJaeM6xjSq7CMaNujbyBOP9YH400xLvxrM4StODgw17ieSqoNROO2i17Yh9Nknjlp6gdGJ'
    b'Oh8tXd6PVFe2tvHLHskTmtMp+k2H4Hwy/nZdNcFeio1YDvtjQ6B28ijDzA3pB5gJxqMflmhRwmyr+WnNadNpcvD4Z9O1UQlNIA+H'
    b'F7pGxRtoMQ2Islf2xl7LxVdocxhUfo0wZPB65EKNTGhCaFBd51CDNNfNGQ6c5ZVhaNmhPTjfDGgNcgE6R2mYb+Ey03gptYHQ5EML'
    b'K8++XtzB8k6lWF5wZ4+k5mlxhQ6kmoY+NZZGpDgPckXiNw7x5zbKO+kq96/YCYA2LaS8IY7woJ6sJIOimP1b81Vrw+JvHx48KATg'
    b'GTvu8K1e3AISRUJVR6v2M/uLhcML8rNJ4kmKwpTgNBdXwt5azFAyBg5yaMVzZDCHMS0CqNsxltfrF3aoxOiSaZRO7UJs4FkB0Gr+'
    b'Y53mX/xpUyNefOg1WFSh2wLEKiW8z0+TC1rQtB8WidosW5wObYROSGrW034RfyYoFSP9b/f7uMicbxch5fy6yA1YFKpQencYV5oD'
    b'ixrz56BrT2egUyP35Kv3fNkfLxm1kUn54er648uwwWZwHo6cbq+5XskjBgYR5Y/zbCvbMC8/fJCE3b9hk6qub1yVjdx3hLMFEi+Z'
    b'Lq+co9/YyBJ3zggQnYnr1u+vERtGTTTn45g20RZqSZ86ys3Tvk9u7hqBBBP72Jb+PzUsQO6AFdZ5HjhIoALy4j7zrx5XsXLl4yo2'
    b'KPF2lZbq8ztQbtze+AZIUX6HFK13SFF+B4v2z4FFd4wUWGQ2R7CV2TyDBMjCV3/izRzIQX+8tFImpYIUS29WG2c1hRHEh079dOwT'
    b'Yg7LZuVxnZoE+i2NayNur20fSDkFRb3NhHlcwY7M7Rvr7YrwcGxzcmYUiHFGajO21vKFCKH8jhBabwih/Fl0azguVnsbURTAwYNS'
    b'ShGEKdsecw+TU/FbgZ1EWignm3pPYuXi8SNXVE/lzAoXoFiu2TpGL5bGSxrY+R6ESX48SVy2fR1PZkgArMm/7TEAn6dtcAo6ckPL'
    b'bNoK9GsxxI/zzIO0o5ZKHuUQ8DChh9zGRZZFzwrB/RlZRqpSbnovF/ktzLhAZ9/HULWDz13OCVnOUVG8XqrTM2jxmFKdPPc54WiU'
    b'J8m+7hBKDMTowfxajaapM6AyrCzkAsyejdmsw/j8Jgol9HYzAlBqh+3IGDzENlEsUCcdyvAW/AjQyD3eGBlmFwOWXyj1ZkX+M5MI'
    b'/qzUI5s3AMxJgttZYcXy1AJLuJYWSDIAMcY6+7SlDatlD7J3ThrMTQPAzHXXzO1gXvd12wCdGZHiet3GmdzeuTQWJXOHzoDnqQ6+'
    b'g8cPhHkQebFKklqoW2POULEpU7pJh2+ZEWUqAAfmgIwbtKBs5TlQj09wepmb3WwQVr+K95TuM5XIs/oLQu7iQ8Nt9V9vvFBcMyqa'
    b'09jP046RctzzcOgFJ89GhQ7411/KYgdxLbVrXO3mB6NCvmkogfjulL7YwdTlgqYVGTElz26UAQ7MWTxD729v3Ki7ujWHwUtq9F0B'
    b'diZXnEOzuieRe75GXHZj1grMkvUCSHEfdQL7rLRtPxszjRcq9ZcvMwgXAtplP82Imnma6iiuRwCMcsFw7x4J2mmithajE/eN7Edq'
    b'O/oL1vP30NkwgQwPwUwyyRGRZhuxx6Qi+vCIjHVigtSihmq9O7A7S2XUbLTTr8YkIqXqHCEL9whix3A1dQ4AnsaJIqGMg2gmEO+H'
    b'7IhXRhZBDQUf56whWw5gvWUf82UkZtR2pzPHBUdTc+8qfHpYjEDbzRP4kawCq+5iz2gOSJvzifqkWveB6cD+DrXdGAGDs2ZabWdx'
    b'9nCrHXTyx+S7vgv6v7+D/ft+e2O8IfehMHt+AqbS5xvzvV11f8++/v6O7e/77Q1mR7yB/ce978if4vmdXd7fmL+D9S81epWIyIZP'
    b'qWnG91cI4A6BWCXzGux7nT4cSn3rFDboo6zdk7k8AImMHvhM1lwegw7Obv2s+f37az6/zwSU+/f3fH6/YYQodwQHopQXRIudcTcv'
    b'F53A33gDja1nxFwGgx11KzHFyGEGeefoCO3t/Y0tP5Hx7WsGphC3jHGD0P2PmDKqaBQWpHlmGDyvscvbNdiK5zX2flzDHpDGhVEd'
    b'kmtPOMm31Hun6hf73228uds2nuqB4H/7hMLW3/jfhUkdPuMmSZxiQJjBvKz4kgJ+qnBmOcDa4CivV40rKOCdMUCW6UT3D4+3PzNA'
    b'jZB392scVgPN02c6VVbw3OgSl6/9vABH+nYBYxC8X4D1fnyAh358wCaDMKC3OFll4x5J16UofMEcxw5lx9OyYXiXWpqyXqNC/oqz'
    b'Ttb14az3+nTWIV18d9YPrN7pFmfHukciejvw3H115qjiXO3TojLNIalxXQCn+Fbt0ICCqqToEWIL5IZ5UGbcOm0VJFgvdWIYnD+9'
    b'DcPz//5t9Pq8jb6ftzHaH93Gw+mOOk6plN/lvEfNmdITneBlreguoa9+eiasUzcD4DlgI7M36v2NS7/ItfarA9GslvY9ZV/ynm7y'
    b'zP4wdWv0fOmPBIpjlKDxHOPtI9Z+NmVbavNbshLv65pmoO5f2PP9mvvtZ3u3meuduSIx7iAzLZ6UczmUO28fqI8PmEBD8wuZ7W/6'
    b'Ddp46zcwfZDu9ryEbaxkUedwwI8jbPAsR2DWbeAMIWA+51C+VwIM4xguGAiTVYvpMbr1WcTBIkeN1OXod4RhXQFoQA8TYADpJ6oP'
    b'My43GGokKYq5TYy1TDY7Lp3Nv15fdOkr7wjn6LGCyC7SggyL6AEmhb0DaLnuJbSIRLVbBElr00srEKjZLHhsgmLfGr2bpB94fWbB'
    b'02ROpO3X7gxshYg6P8SeAMpjHLmdHaRheJFAAyE0DT8ba2Fc93EEGz5OWyebAZ3DYKDCsQoAjUijB6PlZs9iaLafwEn7ciyZ4kDQ'
    b'B7sdUcjn/mweZBwcYODo/O2meIHyQisG2tLIPkmMG0mvjbqGmCxFVZ2dSkxtpgBsb9ANzFTLFSifzUPJ46+9XmfvcVE7e5THr3YA'
    b'mwBwv+hOz4vu8nbRve+XiD3VeS0W+XTHMM8I0YAw6usXaXHjz16ygimXkX87xsD5eD3ACzPAl5xICjc7srA8n1WuI4vMwBLQ4isM'
    b'CT4hxQI6j47iIIwg9C2nLYXif7vcELA70MhGzXCDxyEAcpwppVWDSu8YAND78wJtkJmf3h7Ba5Bj8DIbO0Ecr9locfBqDWqHniy5'
    b'nuMcN3rWM0zTd7FuNv0ljvgGR908RmNaEK3QJaB/tDtA8u2TZ8Dkspfuyxg78QL/ugMSQUzkTpbTqtfsyExKs+WMFG7NxjPOKIpK'
    b'ACpllOg6YaSPFdDmugCvz2uyio0Ufo6uUy0bYx66uXg8tec4a6Gcm44R0qowoyGddYEXklEDzrBEaRYcwIsswOIYw8Cs8Xkq4Wnd'
    b'X9aMmD7TaziW+3TdEAnOr1mtFbMzamzFjJtGs/sIkEOznKQfBTYbDIs/AtQIxKUjaO/Ltsw9aPFwg0mAMPWxjBiuocXfZLfSYa1J'
    b'nwxJXEYMiW8kYuCs7gfhAsmKDsh2blTnoSKE7eFbGBS02oBwd6ZGs3GHBvg4uM9pM+z31ZkGCip5Ic0UAskhsn4XvAWaY8nUuraX'
    b'gJ6RXjn6XKERYRD0dthCaY4zJq1k7vyEeDgDq3GkyjQ9xLnr7WUXWtBIkB0DHRDuioGLNu1TkSIxtvyg9aGHSMdnhY0g0W9jMQ+R'
    b'c9uZ2Vq2IdOGjhA3ObCcHBX9PTugxjTrwI+s072uST4gxndKUe6njXQy70uBwIlVuyGohk+3M2edGWJa053P0DdF9QCt5ynn0f3Z'
    b'S4kZGQyMtOpgOqtHW0+lUBzhN4vFgBWPfjlQm2Km61VGil2vevMZ09IHy9PAnC3GWHBi08txlVyfmU5MVFvtTF+UPBef1bGB2E5a'
    b'kdKZCFDR+t2R3kg4Q1Y5HR4KOlF2r2bHVyzpMFxKC8AOlF5D611PfyJJXAXhZUWvMgKMAq8Bdi7GkEEzzgxjzbBcY+wMf9mQ2fKw'
    b'2sUrUimQpZKvEyEJh1X5JBc2ybk5ri56QBBy/q4hOTrtc8dcOavBP54SIrTC/AFgoLEdlZkRsm75jQs9VFDLnx/YsbZvAuV7kpsz'
    b'HPQE6bfHEl65kbfmHGhA9nBLc4xYKPSbyFZU/MgSlWymAcrueyGbJBaNutIJ3ihZjDMiATQYy2cU2UAEwxE60rQZSBePqXrZozBE'
    b'YDKeaERm3Da7AeHoYZq0pYwxBh3pgDQ7QAhQqpEAtJRkM/93lDAfyzAnkxkiPmOOQJ/t3pEjZWAw8x8qTZXzgCwNulNjot0wiIa8'
    b'DRBoBn2rNuQAsztv7aTmqmy0DJa+WnHDXZNpsxvyPPClZICbEp4YDXvNu7OLTWKbTDvxoisLXEG3I8Qz1hcUDRQ2hjWg6qMdGnQ7'
    b'9sinS14HOMtzJmgNL6Osq9lT8k97Ujs1atANhYz6ASKRIIJr4hwK+bsMk4hcJONIF4M7Dx3XGuaG71hzktd0NgZsG6VFSWv6Q5JR'
    b'YHiABHwcBBJdgjaA6vQBpLl6TKBAc+ObJ3lK+bC1049zoJfODcqsoxLNKjZHG2CLT4trxdpQ8wHHcKimxS2OgWo2fd0MV9ArjG69'
    b'TqM5aUK3QBTUb2CTcHVkj1oEKwPCDvmGTEQ38zvIpif8lunQbo6FoinQ7SZTZEq5JxwVkykSzInf7N5FMLbziVRgJg7n3RwBSNB+'
    b'M0NvltC3uAPMJvCMPyl5JrvFoA+jm1HcsmY9s1EpwumOVguVC8pSkrE9CZVsYyY36n1cnBbJMimwcjw8yo075j77XI2BQ5D2CYaI'
    b'ZRQ+1eN1SP/TgZVPGQFqcnhQjtfRiKQ23UNXGhpUJkCEeXSyDvQAj3dm23ZrukxHB+sne42U8DTgFiitPU5TFf3jzPR+JVBx/kq5'
    b'xmqQEpdjFE1itvCz2IC6I3AcGfk509UKZlQCBgC8jpNJoeeNREiUJ3DIGLwDv/lxS/lZsCntFQ7HGCZ9mIpaTMOioY4h6z5gz5QI'
    b'xYIUHSW4+GDyp3sqgPVIuXubMLMfpLJtQLBpkGojomuY5WKEcGs3xd4jtPGAUY3OgsMzpNPF7J3hsQ+AJ/lXhd7veuSASVenId68'
    b'TUNA5bwvIgAGRruhMZ1DebgEet9IiplovOnTOclUqmBO9GRjdQbQcEZvXtVq5rkRlvcr25oazxWpHDLZIJa7V2RRHHBHFEZdthN0'
    b'kdFoYAFnHPxFnbvufGKHbJT7MpHtHP0Mxb/Pm9KKMLukLU+pjOlwXjDtPlYaJAoNNJGfxzsFgw0hxT2aiBwIPUfgagOuxui1Bgtj'
    b'BAGo3U3ubsdchgVrj+Nk2WdaYvVwHl1hOwpFYxsGbjtt7iNjrFpaF4DJennO0I/GPDVIpa5d2zYmNEojjMGBgR8yuhOygUeXItuB'
    b'fJX+R2EBBgjQDBlm2kpWj7wAOHgoHc405E0b0gKG5s1B2558V7OhYQEIjCY4yNhI+Eio3cVcYaw2k18ZINVPHiXbRAQ/sgwPANew'
    b'63X6qJxCr+CthQtNtCYjTR2Qag1I23hCt0MO0RRkBf0uUNmmoK1jPVS2jZLVupVQ2GQlfADQoC5BF9Qs6+ak9cPZg9O1a2TurOsz'
    b'gB14ZZVB3o5MsHEc+jey5+XYd93TtLGzPooUrwykAcMZWj5O2KSxDwax44RRsIUIwB0LIgfDlJ+4mXOvH8XfdyoVzj0NfFj74IaE'
    b'BYXpf3TmXmVhGp2Xzbc6TjZ9A4Rk8zhlOiIDzHe9xq94uzteQGxno6bDiHHvLqA8O5mLw3zVV5ydo+KGsCXqjFclii7tSME1xgkN'
    b'xvAGVkXaiylL/UqG0dwFUcVl9hxK7912zmJCx9i4HpGIceaczyNCakD9Oxrdrf2cmMiFCyMEvaBPy7maQdIAVHp6P3AFNx2RwweK'
    b'eAccjaSxBhbcMQ1mHPXGKA8fPIxJIhlWnWgQvu/KsD0fxaGFtllyLQLdYWdyGd7lSLKBrT0hYhNNBzdz/I7mo1Jf0XTztCPdgwNU'
    b'fKRVB504K516GSnb6g1+24bIJAZQjhPw0Q2SfMA8UsyE0RK4flkGmmVkgV2LILBswAAFGeI6JEPZZlWfXWMYORjocqzUyDar0kFH'
    b'FKYKON5UXsN0dYK1KofcimgYko15PGOaBGc722gJKob86BnaITBhRG05jbrLR0s1buMa1wygK0V9FqNEKkMh0rFJNLnLPnQfpITm'
    b'IsNPX/TRVLQ2JdpEwwLJIBD0lPkqWTFNxekh6LyQ1o4dkYC0SGraqKq0wFRPF3wb2huVEJT/JNfTLhOdEWkgMVd/wrCESHAZofub'
    b'7A1xfD/zcygPdFKzrxKop4jn8fWZ1Na947FaZc8YD735IFMJhK8qB/8aWX4mzBfrw718XuLu2aNkVLCItUaSQb4gA2fcDBDgwp6T'
    b'vT/CiHr0kDOEyAYAMj6RFrkdzhEdCFS0zrRIeT/TJk07PqeYCwtKdVbHYgAEgrivMf/X/RniVybmVeYWpRA+RtCaG3XiNGs/8xHE'
    b'EachR7RFXa5xM8qXaKI2jzHRhfaqqNO9N9I8PH5QwpCvm9725PxKk64FGqxC/dIE3On59njP+CqYLJRjY8lt26Cr7Sk2M9AAawA8'
    b'jGOhkwwZCUeXreSmwJhyr1C7UopiXOhlteFNgFna4eJy1IxNA1acdtQYvlfD8VvHs06YP/Lk3oybDG5PhL3n6YsENSmXNihMPOXL'
    b'IZL7fSK2ZZp0Ox6HiI3xiQytjfEuLC5Np90dzDGsuDmsd8bfsNi9GJxthE3SQuoiOo3zqNVMd7dNeAzNCpibDEyqjq+AapF58iMg'
    b'9lYNlBaHdaTfUNGnyEeQCgtyd9dgG93pnJGwBGprc8lPJADFgRuybQm4QtdlDo4WGg5haBnRBIfW7fSNpfACrCOcGYTLG+yR9mYQ'
    b'+en4PoSdWZd6xP9n78wSJMuNY7uh/sA8LEb738bDMR8isth8FEeJVGv4qOyqyMwIXMDhbnZsfq4H7zb/9omVZULTDlmqaxD0Kxdo'
    b'R8eby9gEqjg5aYODDfI+p7GCMsDdAeFQ0IKMJdbeST5iJdMbgVLprDBZot9XyOzKBK+CDNQ1sZo4QaAaroiUw2WjFhnpr+yYL8hT'
    b'ntmNYKiyLX6Pdc1kdI8YrFIWXWIaEa9WX9a6LuGcWHE6N1pRXBJjWctvDk0rSh7syl3mG324VTM49HymAgEPz3jnHZrVYkAZPMvD'
    b'M9wvjjn/7Ya82Sv6EoBe3qZhbCHZJ2AFHrNCscq7PMbmR1raQSBlVcMVSUmP287aY6qBq+Jzx4naYbHVkZx5fIETf/jWj6chqw5+'
    b'tQ5Ulfp10W0ONEKGRk9+Gc6P/kCVT842dKpPOoMh828qSpeXwmPTCTDUoJryjHI9CrzJvmisyDaiWKahyWjFEoxVLHMRYbZr5i96'
    b'NecIylBn7PgYGmGDjrgjN0o5RmCnZceSS0qJYUiVivQyUfHgdTj3cGVuHVmAEBDIdXFFC3OjOsZlNlNThCvjPXA9YPhNMYFtpX+U'
    b'JrM7ctT/WEtm5h0NuQqNnRw6U8siXiWEcS8T5WoF095CDT1vFOCb+nftr0EbwXk03Gf0yN6dRDOpyEcfVSGUw6Rksnmh0ze3Ilus'
    b'ACZ9z/WBt7xj5M+2sXnk/WoM1IYE0eFol6tSpLpHFAZbw7gbHRG8iMX6N28f3BQxfDi+at7jPl9ltKMKaNKQbS/OWSXAb96KtQZ1'
    b'fyUYAmlG7NGFZYJCfvz2FfJWKN7uYUvmLZANOJGddMem2NCgn1M/NyWyH9l/o9MFDIjdOvZEADDL55T6ZN/uxs7S8iiXHBj22QpI'
    b'7Ct3oKLfcPDBStFDkwe3kjwN26W1IBVuWy6XewUp7KO7pvV/2bwuPLDpyZd6HA4P5Xv7e1ZpeBrN3N2Xtr8Jkng6Vp90SUgFsYm8'
    b'cxVs1fo6Jt/D8aqwplJSd2k6nbyM366PEWPq/KjnlLBmnRMG08sHVfxNohh7zDi27q0t+CuQukbZ8eG/h/1ttrvV6JdpB9qaxkZR'
    b'yCECNqdHUdgO89dul0K15d8jxO3fXsWmHEvgdsMdvN+oQyDjbZlxclYgOvR7vEpkHKF5jbdgWSVvpyQnvY0YSU2mqnRJYyZFiqsb'
    b'A7RqOGa9El2yfXIUt1gyaG8h/lltx71zQ4NjKBVFOPNUNiGr67UbIK+AWmdT9mEydnpDFhONRxGEAq3ZHMtupS+ah4jOl6R675Mv'
    b'6+sGP/0Gv2RMsJKBDxBzBmVRFDa04XZOTbq8xtu2Vj3SZEjY26jnV/ixa6Ubn+BRx796D1RTlLffj1V9inKoS9//xv7OjBTws9Ua'
    b'6oHKWWf9JD3Pk7u76w70Sb23bWI+9WZZ4wN/K/r9Lju0mQNPsqfy0iVg3bJ5+wP+1vs7AFykoq7BUsi090nt41tM7PLDQ6EKwM8k'
    b'pgy4qP6b+SDUGMO98FadNVKYdTSuRNNKHh7GV+wzH9JPxbNI74Uyfsd5/nZDkFurxhyCDfR+iTHfZuCPYaNmGe5Z4UOCbnbi8Ka4'
    b'h5jo0kXQTbedPKw59qYkLHlY87m/nej4Y0dty2xR71izvI57hhMZ7HJ2pDDTA9QsI7u+omd7W7jQGSyIJv26U/mFMZiVnZZSei7C'
    b'veasEY4gKNYVJS1L8H2teij5FE6h4BZ0yb+f3TQMrOoljZZJ3Pna0GkUs3HF0wn8dRGpHrszCbDvL1iXh2hdan8gKgbAkvIJaSGx'
    b'JiU6n5emnPEgOaeZyWBstRKvCXZygIjsuAu9N+79/WHDeNbIq5fgdaHQTQvKMAfKu+Zhv583mGqcc6YamRrJF/dE6RMWk+i6Kut9'
    b'9u89JNEhPnECk2kC9WhlQjO90zrg2me5Abx/8ynF3iKiJzOibclE7HB+r2xbkp/NYDU21ffhvW0JTUi0OtBQYHU4n6v2296pFf3D'
    b'PNpiT8yW+e0nvIOxYxt+tw6OUhNaCDePjvUVGYE7fdU2x7V907cRgw9A/haz6YoAJ2ySujvSf+3+AsKabxsRRisJWhZ397hyL6K0'
    b'edo/R/mtPnGyOSn8k9J2iD8oFYqnkzMnfVXvAZQZVCsYGCKcxLn+40fQyf4WRfVRLR4c8GtvmzYC0RD6EvCt6eam5j7odba1jBHP'
    b'ajTsMxkWI/2ht9V6zUh3eEBPs0EqfcB11dzufs5YbVdtM+LaDnhyOuJIS5fbd7NpNhOZTp494KTsJL/b7vsEnUS4Nc6i2DfzKxz9'
    b'CuNALWPfIkGKEXodxQkTnverm8ZdV3iKilLmlwrG+SZa8m3744Lx3UECRkyibP0ggKt8rvEwCLw3LBSBlijExPcrD7uFDKtUimyJ'
    b'cS2BIdrUUEnVDC216X1XnobFuUWTbIUqBpkRaQJZcjBAHE4WpIOPgxB0jMspKYjwlm2zSfA0vAsfrpwSuTWCUt/ykY4xdIu0MO7y'
    b'rZAW9ZnJvl+81LZiiMQWJZ12WOBRUQDC3H7wvVKwAdWrsVNSw8KjjEv5ez6FEfd9cWghvLvjsMqJ1T1kYZs2ZZLmk+wphwC+lVmv'
    b'ODsjOkbv31Qnp7PyYCRTdAxfeZ2uYXdvAStvAJqh6dWiX0TaONiYXHmzQPQ2HrYKY2r1ZtnpqouZh4MxyrJ4LRZnU+Wjqvi8Uzdi'
    b'AaRCqU5aqFv2QOtu81KVR8k/AlxKax8DxbAIQKH5c4yaDZ3VKsOZORsCJmP1Go0kyFCtlxN9U3redCJuTWWQbU4jhCoI/8aIdcfe'
    b'Ia1BLbErLyb/jD+jouJO15or0NXwaQoUHye8Kv1K6Dd8sEhzn5ZAzEs4s7eJ/dSQRAel+iSvvdBXi5X+A+0M9chZKRx5b+y7kF+D'
    b'jU3FtkEv7y02BmHiq3uqVTyxczBkbVE9Fd5IlIXR7hPT553p3zZFBtPnLBc346rY1hrWlQ3Zr0phSt1GS8iKTIk4LqvOI9AKej96'
    b'wjqP3+JD43toXunPXar9rl/RP1lw1gD6siN+8abaVOr9nqyLRoKCFdK40MtmQlJ8sEid7BPSpjHsxmHpPRBs1og5971ZJKNnGl/U'
    b'voZRsqahQ4MQ6wZzr8QvbdMC+QmwaNpMayMjQohYvI5tCnxpCJatkJWL6pUTzhNVexZvi4u+JbFB28emu3Mbp9Fzzn/F/3zLbFxD'
    b'Cstg4d9zADdEYc5155kw6eRepxbrbYh24Mkag4Y+x1QI1D3Z4lEeHvCy9LmIS/+W5idIvIhcnbrQHy+BOv3HS9z2y0vQA/l+iXt+'
    b'voRIXwQJvC1jR7/n8y+yaTfdLk2MzkgyIaO3LV6PCQvUj1Fv01YwTuSKpfsUFx+LAVHgwd6oleEksVhMqzkZ+RMS6DhKNb4WpMnj'
    b'2Hfq2h+vgabqx2vc9strSHT6/Ro8W9+vwdtwkc7R3o1q+uuffOb2kWr0ToiDWMQE3pwm3XuVfAYICNAX+jVCgIV3IX4n+PVjcyxc'
    b'Lstme/roj3oTOy73b4d+r+iddDwW3/8d7yqeZYjG07fAn694289/wUL4fsX78zsitfjxiiiwJyyN4yQEjD/v7cCcfq0fxFECOuTt'
    b'ibeHMQHOsENvENx//pwX/2OiSWWaFb+sUFeg/7/bEyCZQeIIGDXWTUNnxwy8hoqd628pKWNHVUrz040eW2oxbM4fF9l7HcyHNxqm'
    b'uG9QqIzwjP14zTN+ec1bfnlNeSK/X5ON5Ps1pWD5ek15UBsJFONHVBsN/r38PGAL0XMUV+mJo6dGoiaoor28jmxKdCqz+Cb+/hMN'
    b'u9LyIv1OufeRTat5qSUxQzFXyloSWTwA81YSXXT5n2moL81oEM4KlJWoKerq6uhJq+voJjRPq8Xlv+j/AlmPGU0Fu4haJ05phtAd'
    b'iUbLGczChtK/UIVoP1ZA6iTjpfquc+bg+BaNcbtTx0juekubr1qFw116genbIeJDjF0hbX1EfNBgr/ORh1gv70ju/m00cGEv79ak'
    b'5LLynptX7BQv+a4xZyUkrSkrYn537cNZojkB7J/FxRrSeaBTr9NDI+ges1XeSBlgvXBfuW4dkZjoHYuTyKdPJ92wrX9OEL7FWUJN'
    b'UNGkm8fgNzR773JSfZ74rrfAJwPqIqK66l828aN527I+gi4oTJtOtbAoXVC42qCsjCYoEoP3Jp8Q4HMfvmhSd04GKzez60/nssBV'
    b'msFxr8YNunf/zDvY33tMvNfPP2+x296h1Uywp3t2QUAqOkXcHVCxswXeFCS/PxIVN32TpINSTl68yZrpyzlgF1hq4bfawTLndqMJ'
    b'9fb1io/1lfZ2MReDEkq49b/V1gGIClFk5vJ9i4jUqBkTxFfXrOLUTVHXeGqMYMtixiZAr8tJnSjHkSyZk2GIuIMAaRv++R1Cv6Et'
    b'QN5m5bBGPA2VtEkuTeSM+MIeMlb3mGAJm3V0hW55DwfzNi12pjBN81Vb/BL84AjzDvA1+Vs3HelS2iZ+MaMim8yIHAqjr0lnNG9t'
    b'7bs73O2c1biguav5XdvQq98IOENfg3gw0LDE5pkNh+rrnS3Mp/0mI6YmIiWbqarDxEY6LPWFzvBbi4WPIiparrFrZqNYlMW9Vqxo'
    b'dGtwFjNrnLiz0z1tScbCSShii+zYit9zB7lRUpY99ixhITlVCH67wBMMV6pYXMfXN+wC5o6xmEHNoFjtUeP8+AYSV5ItY6TDIdgl'
    b'vXsUzb46v38FDYBolhcH0lEBQL1DcJnyZ0SyeDpOKDKGFMbbI7maWOQzAiZo0hRAxja3HsZeFKJ5T18qVM0HXPr2bRMnja5mLVZP'
    b'U/5EGU4MPfabFOjvfh0bBI+8N1MuqehVC5zivWxUZWCD3/nyITDMbUlug7a5zay7GqDc0dr2LieJB1bPTnW5ppYg+yQq+MV40JKj'
    b'dCU/SDSjywkWh+llDeAsY9EdmWfsmxiQ8DenpwPs5h2rhU/y7QwLkULskg1x0QkQCwaHdYN6QAirrlU7uytDub9OU6fNDDt+XWdZ'
    b'kQm0meZ5ljvwLfKQl+0dJmKb0rkl85yMhe0I4KKgBvQ1c/mSeqe5OPw7ujPo1RtDwDiM1RgXTjU8HDSQqq1zepNb4sHuK2x0YZS8'
    b'U0nXj/FNsQg/EBLIcropdTpNN2CC5hVneW1QZ5gfmy8vhr2ouEwOpHzFr89Qy42dr7HJhh64I8wjwrS3aAO2A5PnmrXFpDxHiVVx'
    b'TFemUKSOfGv1WiYHqj9kNJV3R64ByIZtdEEiR2xgFTn3XUHDRQRetO8eNw2FIdG18wUIOgjIjLu2MHHwfK4cfwly380VJg9A07W7'
    b'5L4GrLh5AI865O8o17cIxzi5gF3fOIfR73zpa6fU7/187xH+6FUv5uZmvS4WSaMv4Z4K1GGTewjet+L7DsJnJK5mDGrq72D/rXdn'
    b'f4bURnyZ0RSAe72UyeKf9Hy3S6Gnm3+wgoAhUGm+jQgoiu10+Aet0BdiymrLah1Et/cNsPHBvL73MxzxMeYl+GgFMkEpvzfUsI0s'
    b'CFNTSoRMYooFz1xtmBN7RI8+jAxxg1t1fEJrGbk/LpNsRzTIslv2FtBS5FA0ad9LQOtO48w7RRillHAz4k7h98zMLMRR3dttTCze'
    b'NyNnfQTBq9MJayO2ERqiA6VwnEX0N5mCrZuWjM1mN6LQWvQkh6+yaw6k936NVCsgoNmOoqbgKMRAdF8w8t/Oz6gTRCoNntSRn4Ep'
    b'rEdIkUiSHJ5WNuvkWmoxzTCKvYeVBOPq9b4mLNPaT9KrvOewuIlXPREyIkf0SDSOowVgd+WlUD/kmCZrkE+MpJh3ieixMSHfaQam'
    b'XBps4+9llXtNdZg9XLMR2XreWK62KQ20MdESnZTZy7chOORSCGQfqzPVuSvzTJlHeC1VFeplR7XOubNfwRSWE0TU7JReS03590Nd'
    b'SJnQ7FB6S5Y6aQHm3FFaQdREd9HS+XnF5c9zDSvMap/iSb2z5lGxynFDRHDdiIjUEJr5GTkvL8RL27upWuntDT2uClt2c6zgsV4R'
    b'hzOPzeH5UIpIzek5gsNXQqw0qCsvcfno0JYY57L14zVVIPpwi2gU89eus/saz5gPfXITb80zNi7Z2m8xm36YNQAqm6CWGaooXPLt'
    b'5ppgRozrxIQvW2QIfDwGy1Tnk8Z531ZUsslBlQLb3+KSWbl24ys9ecmkqzLpnaRbBToHDarzmSUohLLHPndIHOqfITAHkeuuFV7i'
    b'HgH1aZZopC40Z6M6kXTZNvF3ZlDV1BelJ7u9ZSBp0sVcYDpND7kG7yEw+Sy70ecURF/hcgWL5DJVCecO9+NbdmBXmKLjn5w5s6LQ'
    b'Zz3GRbJzl58r8re7AIkuN9W9cYE3q2tG64L/DpP/BOSJTj96yR7GpiqkeMntDZPFK1Nie8OkeqJxVgRv4hZpLHVdCwlRtFPZKnFJ'
    b'+YpvcFs2jrnMPcx2BvWYNT+9TBLNahvjQSMvlGCKvIuB7tdPpHnGW/9vudnhiDRgIFeJO1tTO3srDqHGai7LczgkJ1XIog9x8Lli'
    b'2cPYEe0PrvOjeQwAK/OXL8Bz0IzmLfkVRdO77zHFWT8mJNx4Ubf50UpnsMXpiSR+Gv1fzAPizqvPS1AEzzrsj0Yne3WlVhYDk7cv'
    b'vmVi14yKYpZttNv8RpOuS9Fnphb2UKVVbtvSlLX8fg4jYkieQBhDsWha6YoADjjTUmKNqcih6H4cOmUObF2kHMLhW7Ff4S67X7CM'
    b'd3E5NuhWi5Gdsd0bdEw8IpZDqnPj7asEvbeog2gJXxdjaYOAP9Xd13gIhjYXfKh+2uH2f+1NVWnLPXl4Q4pvMOnOfgYlPnREXjys'
    b'J7B1V8dAprq04PNCr6T3UgZGEJr+1mrKCDBouPOCkofEnFcVm8qyKtKsDvey63L+DoMTl2ME0ocSwRUTEHAUGuNeNGXRb/ThN21a'
    b'CPrbDq3c9x+5gxKiHvEI7HlwlqZfo0ApXmreEk2dquvC/jxruKocnzOrA6vm8F7iezcWGcXqd/xB7PyzxM7xK7Hz/zig8/7HAzrv'
    b'vzegs/8lQOcPwObfQuj8fv1/DaDzG8gJL+Mb2MkH9r8O0PmPJHLG8Regzf8cQicf/qA8gtiR09u/h9n5J0zOvwTx/BXZ+XcDOg0Y'
    b'8w39VHyxrMTbTGt0oCtAHwzyZfyDqJ7335/q+X+U4flXQjv/v5TOABYHEvRvpXaOfwa18x/A6Ny/gj9/UjsD2oc/GPPiiV2GES19'
    b'2P3XgD3/TUieiM/JUTw9KmR6igwk/ltsz78O5fkhixjv9K9He/4JvBMZ4RfcE5whLsvt8dL/FLbn0jyl0got9/dgn3832/N/juX5'
    b'K7CT9/eL59kMfEkVZPiO/0l+52ZQd6LU/H5NBvaQW8hS/yfxO/9FfM5/DI6T9gwukeG1298L3/z/oTb/AGv+3wZrdimxMAzd0KmM'
    b'twHJhTF8hgt0oEzPm/rP42rmtHwF2WbRyt5uO7sIrqx5z3ZLj8z5dE4pQ5D5Vc4Rh1osb9TQNTRN3ltlki+JmTAZneJKRakkQMG5'
    b'G8DOp8mjt00spBAekppR7KxQYjcARCVF1F8/mOpEJSyeDxhhkdK9P0lPCtS0A2dUuYf99yVWCndoAAAJvx56tyHDYf8l3zn0nrQN'
    b'xXBKrA2UANyKsZpoXK5qUERJTugltwAzgoZrpNCuU2MPaHAmavckL0W0FZovawcYi3FI1wAtxLiVacdwUQ1lDBaZ96qhW1EoL0KO'
    b'mMEwhW/rlvRDLint6kmWKOCR5sQhs3xAJvWuuHTk6FjnBy1H4WOP0bAYpvdrWbEn1UHH+tSaiWXMJPdOtVvdGEN9yhDJJJKSosBo'
    b'GJb+Kg0Cxzo0iKz2cK0GkFp0UaqW99bcgAwC7eje82Dn59feDgIQm06CessZNeYgRxXAicB6YNrb3mtm7DLQmVCDxpOEyaS5xBQZ'
    b'1HvOdqYIfKFD/el6ewY2l7J7oEM3XK/p+ey4e/T/21Hw/Lo2O9BZS0S3+RB1wlQ5/FwGII7o1ZR7BAyhKnW87B3VDuADnsg8jqGy'
    b'vJvGGMkRHUQT1pkc0YO7asYohfbcosb8cESrChFXP3SL7IKeG8k4nDEAFdOLUkkXPicuDm0qH3WcDyd0cOzsL07oe9fuSLbXYbgh'
    b'v2QAJ9+lYAohmeTQt0UyBOpfnNDzruA2pzROKN5V3KjJCeVe246Pf+XloDaYgSGiPc+FJAHoRA23SM423Mpy88pEmty3A8IOD+ey'
    b'gFZFxDUWaknTPQqruGG/y+88zaGM2mTwGXbnJnBk4bxkfh+KFS6Jx5g/WhaI6HBJByRr4P25yKySK/pKoHftuO3DFb2I/nZUwQuS'
    b'NGCq2ISA5hazpovYBk15VffWMAAF7ldOzZEQ6kdC0ssXWHTjarLKm8ISbd1xVaGrWNgYa8mPlaN2gc0oyRHleKQ8Do6onEru9JzK'
    b'xwMh5h8izzQQ9+4+WJttYXx2TqggG+/nYr2FbfU9jhK0x8c8EWRd8uu+SKLWOyE0/u2OlipyNLFBsTejRHzv60KXEkSUt2CAv4QN'
    b'W2ncrJn+wSewp6UPH35MV2pCkEXfo8o46kYVAZEXBecYGVONxX7H4cAhrSvpGPHIcr+VY7IlKRIQdlyb9EmgQ+ViGo6/TpHHBbB/'
    b'PNKd42CkMvE9OzrHU2aGBWe6V1WFCROYsw0/qrKcmUnz/XsZIYizLVQ+QA+3t55su34FAMEUoS7kfGIyb4IxJauTwlmu86EhLv74'
    b'K9ycAIzM0KkOBOXv2fqqO33AxuQHA48HsQ51OW8bH1ZoCEWNFbpendZPS1bo+1waFIGgAXO/ppjaxT/ba3qkvsPih/hEhoyW7NBF'
    b'PzXG3nKlov9AgpJoE9GQ2jEvQMBDQWnVlvDQhdzmnYvpDgT1VAACxJp4HymCgUhdlT0cAdW6I9lFKO37W0xpY8etxKZmc1IZb2Wa'
    b'rdzMvuChnsm7RUg3tgtTMiJzx54rYuK5l5yRsNBJN91GzsJYYv8wvpZtcpxKx6FPnH18BIApl9/0IZt4QWO81AI08zg1Qvd6wZqa'
    b'sUcEE8XIZ5W0YUIWFwpnukwQH4qWDI4EQhQOYEfvGSfkEBxa9poJF32nEFGlzRGh3I5nZnM76NPjUalT17D2FcUoVeyy4Kd3bFw6'
    b'HctLA0Dby+4Bon6+H4OU4fCM4KgeqGgD8ykExPY6tKjfjSwgmOQIleX4DThrY5L4ftsbtQQ4XGbMN88MiQb96q97ESIadvg8JQBM'
    b'ch9JUkuTJhveYlwoAVneAK1g47wAr+dMRTT2xuF1JiAEGEMjpYgDHwrFbFmJ9eQhWzlmuQOtxy4BQsCWc4fBVKnxUH+Q7urucipA'
    b'RM5fobDDbgq3itdtlRt4PIywznxv71p6bk982gDNVMLfw3HDgxytVsSbKPLCNbaIV949bw0bfuA0uZ7cvuXQ03M04FRZqj6BHc9F'
    b'JtKCTiUJ8m/RDIlAPh/XBcldb81eA8O0blYXTg5Yg8X4Tf7ErAtZ5ySCek0kdreFmRQ4Z+NakMh4VFRnf3QgLLu+vPW4hOtn//LB'
    b'98UsAxo2TBeoNkoIX6/5OF9NcKPb0GiHHgfqWslAK7O0j/IV48id2WMuJIHvsKoaAhv1aexq0LEA1RjfoCnBWk3byDh4iw55cGAy'
    b'OZElC72J7vj6DgJvMMEt1tLVYGdiLysrrqYKF78j7hzIDbGlRMLBqwzvKV+qxVdZ8VeSu8FfAAAc9AMswFhz+kqCMwfTnW7gRq6L'
    b'mPftCH8Cd7UWC+pujHBmnQfuyoDJJUlYFiu7vtswWd0MsvFNOU8DDEYzhLygUZ0WjJkmVfQsEYcTPzQAEtBmiQJ3otyH2J1pJ3JR'
    b'9maWJXdNvnNu2RwJOiYGd+lkbXm+/Z77Aa2hGVUuD/379X2+wIqnBQKmcGUqwltdzGz9CqUaA/hxLum3QXEf793wYmaHZnrE879D'
    b'DwuYGwP0Cl8I8FAQCRHSTGkN16qHnAPqHV3WnVPyKmLFMcGcydC6gtRT1/+eRWT/1Xz2socAd9vsbh/0wrta7eVyNZ3aHIkYMG8i'
    b'MnlIr0sxqOxlKB8+VoJdcCfUD9ftSGdaJtIFa8jYWNchezccm4NU9uoIBy3soS7TsWiOJoMgshGXveKNpVFVDYiipc6Wx2k6nJlZ'
    b'YWTSGu9Bhn2r9D38bcfi71KGHxfkbrUfr7IxjPSxf4MOvjWl8YpwYgc+TvtcmnxPMCnNUZv4Dt6RzWr74sT26pKmbgPIuNixkukf'
    b'+1Xu/byES2cVQ4XH1GSESLIzaDPVge52hebCcT+CGkao2Wa55cPEfO/0LSckulVVTrMVyqMAtPKWYXsUT8J7AC931RkoGhotYP4T'
    b'uI3J8Z3lgfzg8iuJ3AkWAjxa2KNUzwmKbUNDQX8SZEOVX2tkb4/v25m4pVmFPiisrSiQEFwP5OAz0LHQLbHphrAJaAfWw5vGuiX4'
    b'6A0XaKWTyj9xwwJtR0X1JACZHofg0WlSfkfbLQhnQtFLx28JuJugWOHJHD6kVb9BCJJNcGLVE68A4L07ObZVogro2hcHNSFsPMVV'
    b'AmLJTq6fxVruuqFWEDrDyTIKUgEC7fkFSlBgiawV+/k+LMZw2tCDei+PjTXIsOy39C6MMyYOREf5tq8bay7uXr5N/2JMXFvRr06g'
    b'xOqO1XhvRRVVVguWbZZcGBuPGQlWVpcTZTnbAN9Of27z5z8Q6IQhFbPnbLmLtj/fs21gUECw1IBEyoe8FzXrkjLWLz70oflJHXBe'
    b'uD5tuF4eF1Dfc030RQuMJ7n1kzkaVyp94QqpduikZI8CYikD2VitTBPfP/DJUeEoZLr1zpkZZpgqYD6mjBB/Q+wRter27EZTlFzr'
    b'twrhyhjsncDWxsf5J6VPq14xdmxqVeXzCfHPzImqRPW/jkh2BhL97gTl5H9WjfJ7yNdhSiYG5hgwi9/LgHqeZT6uDQAKXbbe1Csy'
    b'8tFmFIc7PvRLDzT8VNi7i08M1OMgSrO4x5KPn12G9nMp2eToKFis88tykAFxjXWiad6x1V1e2pcD7OWOcTzmLVxUN7aL7auhkk0I'
    b'pW34h299Hm4OWQDTuE3Wld5k8lLudhVHoSOoHMCQMUOAZSkc3xJBeiP+jD4KgK/3FJbskry3hm6EVZs0cN8lYKPh88VEf4ThVO5c'
    b'OIh50Zp5ExhzaNdFmxzUDg6NEp7gxYAyKYVIXGkzrJD+4CNgvhv5LJ0cs2V0qCmXDGyBQGYg/3yXeqbPxsKamtnC4PC7jlIvQBW9'
    b'/zJ8R5oIyuVxjx1pMg47ZhDTjsTdEf5vC/MBtstZs3cKOaG5QXhRxNsNkMppYrKy97hzC6V/bpo5Jqh8bxvW2fgfVJuVMtp9iuab'
    b'bWTPrcrj2Ygl8wUpWcxb8GfmgsSbscZwdvWWC+Y6pdBGgMTxvSrB8O2CziL4mo4YM+jsJb1gGb1X0Nn3nBE9Zg0Gw16t63ddA8Ix'
    b'tCo3OxJVN8c+4rr048/ClDKIhOS3PpRZrpd+rVMF+HZO9QxrAgkGji22o/Dxal70Ni1DDmC3wHbQHd03qnFdoUR/I2VtpgEn863w'
    b'1ltO0MgJGBEKA9W0jmCTSuF0Z/JlgcmtVuN4YaD97nwxU6dcohJI3izDm+00JTXRBtt1K7l1MC4vpee9AdvPtQE7N+d3lE5uwnsk'
    b'b7bjS+uzJFQf9D8jyLwHE/NHKzcVH5emGxjbTwwNf8maytYpkrC9mOpRoD3umcuS7bjaYqFUXEGA99iC3z1/hguiEmdVeBDDI8d8'
    b'7+1x92Yj491Sm/XgKaehfrbiQBRGPWgBbLKkZ9Ik5FY6szdxjBMxcKIXSirT5xNGkmb3w7cqwYWaveaIDEmFrJ8dZw+LtjrHkHbH'
    b'Vqyc/2fuJBebUJYIP/6+boR0xArbTpTFhIO8LcYog/qckRSSjxYVwpJ6tdq9WD2RTSv3jpk9kUOIHtVX8GcnDk9VZzF7LTr4Sskn'
    b'8ErwNeuIpser9dAHeAqDtO2c0XNnSiNxLjzEeT+kP3jR1sViwA4EyOhTZ8B17Nd1FdQZiDSucEI36gwYoe8dmF/BBXRg3j2rJIEW'
    b'91+1Ho8a6AATsPlGPBEQBn6lLPyq7ueuItWloYSIdANeMQWDJV7wq4u8cIm20yg0VFc4Uo2dLY2c5rrdjV+a0LgdXcavKq+rUeGZ'
    b'874HeNuFQKA80pi6TVC0P7+9jLib3J7plko6m0EZ7zKza/LdBxb93pxGqPycqmyJ/AyRcU/RKPKg5jN8G/rK6RS9eH7nmsjDWgJ/'
    b'qksIGrqd3Kn392WJsE+LUk1UxWXwe80/oCfPleiDTYDDEZBJf76IJYqkzPFAUn1InxiqBdgBy4nSFPFKJZfUpWC4Z7z27TwuPmQu'
    b'HXxzCdnS23QI99ERCYPnPch3eisHTUoxY/e1hMOLdyugh+9XAqQ6cv+9XKRqWMfgMLGM7s5Ph9EZcscs3aqK472jkEc3cHVJiEKe'
    b'6lI9rujbqAKfTlahS4N3WLiYGDEv1AR19+T2cRk4H9jhHhKvJniMMZKzWrfivRYNNIv008fPGI1uRg0QKiECCrqJi6sC+d5Npsal'
    b'893tNzD2GHjRceUZqhmNR7P8XfBr3ALey4E3Mlo/GxTBWhjjMwQRmgjcZ9/hyc8obbs+4UoQC1NuBZOX4dBkUvkFJfWnuyi+3TLC'
    b'DzEJjCX93EXT/9696RwV1KXVNKkq6Tm7lnX7eIBR3jOIsilmBxWFMsPKGPyE9MVJ1Dy5oReOlVmt6+nTrw6g50b+TadT4Dtvk4NW'
    b'Fna7JbBuaLKiZIrpwls1VdDR6GEAvuEzaCE+OtBaamAXOCII8KgBa3nPAVGYJzZhovsQAIzoJaODQCNffAdghDZ6zTBFVAqh35bU'
    b'mMqyx6yaa9TbL118oo0MMpS5LtVVOyANbm7n6ORPjFTVSUYmdPaIsFzC9d7DkZW7hvbDXVhgOwYoHceNHyX3wVc/zhsXtnUYlDmo'
    b'qT+/QBWOiXav88NaunTB3RERUFnlAazlvDFVgPe3rCqw1gDZHB9eame4G/EP+ovqqZnndDNfGv18oh9q8wB2bfJg2Zzi0SyRT2Of'
    b'4jrpVZQBO0LX0lWxOW9yqNe4iJLNHKR3SiDbSzcQgW1lJeyMDDbfMLaSmgdAvWhrcU+0W57f7veuGc9Sobx3l5iXQchk9/E7btQq'
    b'BrR1/DTEJpVtryDbaQy6DJUr7Dbtwm3Ydfm6EWW5PBk/MSBqRuDBUEHNDN24xCmidgtTspoubyapZf+BWv0DtfoHalVi+Q5LH7VB'
    b'oFb5tcha8whjhWQQHzyM1vYHa/W/wVq9f461GnVpUz1Cy9bNvFQdzawB75c6FNwrmJg0raoNH5Bts4W9T9n42lz0ERGPYd9b4pmB'
    b'9sTJ9hqTYAogMjq4TU2qLjBWiS5ZxGj0vdMTitiCGj76L0viXMOOqeGHoZcyPPD49IHowJksQG/bZEZULL6rC022kIHbxYA0CbDz'
    b'Ai5l8N3m6ZwtR3YAy+Y+iSPhZvHevFnT5zXBEbSa0VGYAt5PbkyEJjwXAWjzfhDrG2Waxb2JioA2w/q2Ej8uAij8/iknlBo5xxjh'
    b'dlJdoDWJ28Hh+t7jFgERLPH3PiQrp4E2GyODntuffGVQ+3ecL7NkE4KjCLPr3wBcvUjaTTwApuO86q45uXdA2FrFFZcMCfx5E3CV'
    b'bmBZZuU14GphIj3m9Fwy+n9lnh497E1wdrsZj/N+9atc0uSPsEqcfqKBW9nKeJuxTZLQQx/2hDNjInYuRuIx/iopCnUmf/Vd1OHu'
    b'BDTsDFUKPdCDr9Lnp0qGP38f1GNNrA41DTulNUiEY+2IF214ZWqJhiash1gCHuztVtKylL//bDxWCHitekKj/CsA//r55OrAItlB'
    b'LESLsM2/kPhgLg7e3S6WkwkaowV/tZDM022WKbLYW+ermdDF+KsLO4ZtFeKvVvGXzhwpU6ugKj3ME6O09r5eYzA9hkLLnWrIGUsT'
    b'0jC06IDJirn1eBwpXmHAd2N/N0PbCXqB0qeN+kvn+dUQJlc5Hr5xzcFtiTrEOQZVQY2bG6gd2jZkHKX2W+LS+4GAoUspkZR2RQja'
    b'VDvJbKFlsV32qY4ZHRDvgUgEeIiom5kVilfsFZsrMNQwuOBfrpDDvSqUWU3/EID1rGbHkn+M5ez6cnqLAeZDSrnelg3cNJNsMYt2'
    b'I2OLU3i3Zvk5C6nSJA6LhZbJjQMInfcNzlzHJOJZLgIxkTxMS3x/Ym6IijT1naAq7zFDhuC7Frk970hyajS9BnRwxbMRtGv98hVy'
    b'+gg/PtXArDr5RN/Bd5Q8i1WtGqiYaboxVTjlyDcaoRfArtesGaPe13lXo+IIGLmV8MnRqQpBcONKSLc6jzl4n8XlAbKDQiyrlvdt'
    b'ePH3im/DrMHngqzVVNroC5jDqzbH5O+A1iV0M+mC7/25Ug0HtxS5P9nBwXE+fKzet5diXyeWqTnZOL7/LG6pLOHQmsPGxOisO7Ba'
    b'H/U7ExGo262rQbGkp7zLp0JDDhw6bV24hcW0I81OvFsVupFIh6+fUtpx5CbVL9QiO2IsPCVKPBjj7rJRv13Xuu1Qrgbz9m00xRDG'
    b'rCVaHOTUnADMYYeq5QZzkPD6Uneid5c836WdlrCon18Zv8n5oFTcoNKAHIWH8MXpqNMHZySQlJ6kU1QBqzuVZg5KDGMEco8A54Su'
    b'fUfX520l7+frN1imBGIDKG7BMhUpBq9U+A7qW75BGTDq+NsTh9HCpDzHesMULQkVWDJalPbiQskDv8MKgrGpoCiIqYlmzZFXJN0U'
    b'04X5gS7DNScnODVSyAcdes8mw7ZJmybaskhLLzQs79sxxF2YL26Nxs0SKt3kc9pTMHl22vU9LuW4kpWaGbC1n19gX8JXhuR7ZzYv'
    b'+2tbeS1XxCYhSV++U4dHvJsZ7hQ3Bb0DlaTJ4eZchfge7boS30GvXfrY3sdKCB+BA9ePiVeiS5M5gxWp02gNC8W2bCuKkNPup3YB'
    b'/3ZHKKdRWxKlFDAEFL7vN6kf9hdoXlf0YiktwsrNODYGwZrdjwHChQhatFw9VSVHJL96QzBNswGMdUbx0Wm47BVRyqJtKchwcsg9'
    b'FHneW/Rk4C1OJvlxedtUQzk5e0/Y23e3S4Cv2LVQ1qKvOqqqipHZAvjtyv183r98QeysJkpsi+eUMS8zwW+mo/fngZP2OsJiiUHy'
    b'nvAGNTCAfuXwtMb3XPJc1QzvQ3tJWGxSHOktHv/UoThik4Ft1YLiOGQAKmEAOKbgXDVpD4iaQPrGKUH2EI39qEaxOZVAfnJWlzVc'
    b'VOdQ4tLgytU4Rfr2KM9o6MCwbT6IV/X5buil+ZxfEEdpmnvqH69a2FZb0lDkQvf+YWCNDZ20Yjq6gUofq14UyveONcW2ZfGAbGx6'
    b'kjQnylJCuUNnGW5MneG2ddDmlun0pgERjO9QUzMhj5+fWFBHGPEKu4/iA6n56hZmyEKDllYsQnpJ90Qb4g6HhxbiEBELnpEby88v'
    b'IAdBfvh+9JGp9ux4JjmxfQUDJD6sn7A7PhO7hU+EDNOSMxhVgwt/CzII7JuLzI55PZjKPT2JUH1dnivC6yOijFQNXP/T9K8WC4vT'
    b'4pyb5hfFrJBhEKY1LsUUozYeo8V7uf4MbNI5m99axqeXVLUfwTZmqTEWQCrSUCwlDkMCpZ5jAsovNEwuSNCUBfkKVNaWQ94COW9H'
    b'04ofGKPldkkvZC6mg2t+xYELgGwZHsaCv2xzzU1VUx0KhdKtUGt0qNtIcWxCVI3aiVj6ZIcStRA5s1mjgPNApHQ+6GPIEOZQHlKB'
    b'NQ0KZ4TTc7ulal4lsh6xmClJMPUddO73lY4tSO0wqts7PKyoZQTWNDQ9w5HIw2zU906/GS/TLSN4RYFaklhZpLEv9cNFWt5m5WoI'
    b'082k0bwlRW/7jISdgfn02Iux3LSnQlPN/VCXP0avd2SKOBLYEWFq4C1eyb5QLNV0ULzyhflED8EON9cCa26NkBRimenY9tNLxU3h'
    b'bZTvMCq+3rg4CuwVxyW8gzMtCEP19uhWZPpXJGteKB7sHsN6e2UT+viz0y25abS0dVNVIM3SQovn6+v9zqQKtpEz7EaMSXeWuaaY'
    b'R5rx44NSRlgE7eBJshu9IK1vg7tOsVD/ePCa0586nsODrHfbpVXFOtkhIHf3TJUa5lrwrieKJqXTTg9l1kq+fI7dqOZKfRQGudpq'
    b'YiWj/1KapK/kdyATvO5JAJqHYiugkZqaciRWm+LiY5cgDFjY/pygoH5CopbHOa0bnteE5Q68U2zUKwu4n1+hgpN4va2emObKsJU0'
    b'py/WZXVWCCYV5Jvmnzl8oJMGZ08sfVcI+XDTBPoJZA5+3UetzD+I2z4FwvJgZI3P1KvUHSnuiqwHwiq2L/oOtALfb87iGz1sisca'
    b'8id0D1tayrR5kfy3cS+mOXjp+ap2jGnNXxhKYbWgmzUgSVN1RlFYrxI4Q2851UAnoikSWeQIxhvEWDSIngyyEPGcGNG+e7UsGX2m'
    b'M5UdCQJidLGY8SBFOwn6bKhWOBhiRjLebg60JvtYB4I9HdPM1UCOyFXMbpPFcgKIPbDmtAQc7ARbKVXVe1VSeVDYx6p/N6j3M0Vu'
    b'9DvgN3bj99SlPFNNDSI9Stai1CAs84iJlkkOTczKVisGollcas8SfjdZbhN1hItwcvmk0xyZp3B4AK9bfxZWucr8dxsrwSIGdVMU'
    b'7N1yQ8dHw10nteOsKEg2H+042nt2hPtlh2jFybnMgwFw2WyDYRV4hCgelBqOZsSXNSLf7rgWQZ+F1FzTqhlb1pir6AtFrxUlABzW'
    b'8rl4MntTE32ne3FrMOocOdb1QMr7NqnU8VEYzKWA6li0C94DUQRhg6U+xZpZ2kzUL1AANIa+MWMWP8PXI2sWNclYDkWRiBxr/auf'
    b'rSShFCaJq/donSEmwEXHWRitssp2Odx+q1+oqc81s1mGU4Y639tn3J2Z/V7TQFvKapVffBrDEmAa4ipG4dE8RXAEFt8ooSRTv38Y'
    b'udJGVOO6uEyqpiL4PUfv8etx0/r+QdnVN9ULR62LEqrYYsVVd+I9Mict7tSVIa5xK7jeJ+EBIGr+VtfbhlUIMUdPZM1BFjqm35/J'
    b'G5lAt6tboVneb3PD1bzCGDFkxmimkti+vEm5R/fRQlRFePGSqfBrKOzkQKbeIqE4OZBbVHHWkZY3yXDviPWeipo/20VEqpXfmd+o'
    b'BCKiiFO1gEA8uWszouH+vDIiZtBtlMPFV/diA2ZG31qanfncYG/cqIyriODF+YFDCbSjIBis6fqZ+A6PY+VV+AqzQ3skh9bwPQp5'
    b'fDHPVbu9ntDES9Z8YNglzmPSpCkn3G+ITrG/pm2aWLdyPO5cuzrOIu7gVnqp80VevUcE6nJ3m6xcJ8UxsP1gmZTUXQwRO2fyAsjQ'
    b'ZZaQKemkZfGR3bihUUjijneNnbZaBpgxHddKG3SD2s0+3SwWa27UQAWsXcinAJhDe4POm0tOW6l4V94xCrJcahuRCfTJDzOvO3aJ'
    b'Rj83S5fYcnem8ecid3WsLI1AIvcmG+OKoIfBvsedoEVFTGcfqVoJz0UR0fOY4lu2so7J6r3LO+5fjPb0W2U9zOJ5H/X7IeP+JTt3'
    b'iRaf2AIcFoduQYwZ1Cm2nc7V0xMQtbMyGQk1hkgunhYjqsJB27fe1Ni+ixEWxWhRH3AuKwD+2Iip1Wp0IxCmlzlnCnYALwvdkiET'
    b'A3At8LoRkKnTEcnXsKHRm8SCOSIFRz8i2VwRSnOg3DcDvBmuQqWAzYVU0DbYvX36F64UWmfPz+Yormg/1p7UCu1oTI9NVa0HjRWh'
    b'J74EwvAy6pSvWHgAgDO84EUNwMM1rXfDCmYwqfDq5GRwPWPp593u168M9X+h2zrURbNYduqJgi1nsas5Gu9dHyehk46blzYOiVZY'
    b'hBmYYL3IghZ/oXQOaQMu+FbRkqT0dyH62q7L0kWuys3tLWQJwxBDSdxbQ/itsKaltkZc5GSl3cd4HLrIiYhCtHqsXO48Q060VF2Q'
    b'KFRnzmynJrbEo/WscsmLhdcU0mKBboET9p5c7Sah8GqJ2ONde+9l99XKtsWdqkZfgIY1t87uKHqdmZhEuw/LePKwGFCHlZCh7Skn'
    b'pY0pdcFCO/ZW4Azc1TtIsA7dzwXrbZd0LXuYdpu0O8ezarhgvYpx4f9LgRqP9xpRI+iCxQ1YOXYx+MDOSFbHjT4WV4HJBmbZfRKu'
    b'4dIBhrEykITMG8VEjLDiIvCn43BsFq/z+cx3npSdEawCrVeftjJ/Wa70FiuiUH0nLPQVrdC8ohxtlUuquZhZlGeTdmI6Nt2yiKaZ'
    b'RI3kRG7SDBvea+jKj6NlM7xvpVtWB4bTTJGuWxbqQnjSdectC7A0K2zmLQvx2DhWObEgcbHg3M2CtStcr/tHrvVXCUgp5BbF+kNI'
    b'Pa+Hv4m+peDXnmFjTTH0fXvaCcdZhag0XRoEfwsBfnUCtM5nRd0XJ49Ig8U5gCg0+W9wiV7hN9LqxhgeRU8QgSDpllFGtBEWN733'
    b'iyZp4dWzBV+Hq7BICRvwn+x5E8rj+5sMkzVtiCjW/SqQVZfEiEb+q54VAiOtxI56ye2cI6pPspfYYj82miur9HCzmmqChU9v2iSQ'
    b'LZZJdWknsW/AtNFajE8w1NsKiRxLsQudJDPR52Vry3SNhqrmeudYe0vxEwX17taaw30JXIppCzjmIyexK3rsHLe6oXCRRMpuA5o9'
    b'ji2Xm5WmkBAKOYQpz+UtuTMr045r4FDKJcoQNxsp1D36CeyFXTmfocp9xQ0khLXaB0eEYSCzIIrSQAbTs3I/HBHSYldPzWB9P3al'
    b'/biiyMQUzrw4VrH05L2m9fzHn1nDRLmSf+2xUhxV0G7Kxyo3KKKgGoaiH5MRLmOLkRPkEECZxx3Jg1Mqk+rlUsoq1MWhaZHBiGRl'
    b'cQDV6L5u8BfYOsKWJaXIK7mtG9sFznkXl23cK53XKOO5us207eAq38bjEuagiYnv2WdgDojOJem4Ribwq7kWLuOeOUTgR93BRzf3'
    b'x58FoqQGbJ8ITXIq2SYyC4R5oQSNmBCmawm5VMJdqjMcJBuj2k5plZK8I2+RvOC3XZnqnXUGje22qQG2k4qoZd6mnUpwQNQoV3Y0'
    b'b9/Bpmzpm0c+EUvkiI4wW77vwDXee6FMDbuOT7u5yT8wxStzuf/URYYg0PdIZKOWsGN2/1ypFKHMxUaG6LD9AznNwhTzs5lrusHj'
    b'LrdSm69SV9K7gC+yM7vsbQrjBhZ9ItjAH2mqhCIkIw1On0uV9vMvoJOZzBFqdmMvZE+aoKGdoGhlXPeJLmD69w6FHFwx68hAtKV8'
    b'RvRpju/kKgVrc1PK+EbLeSVefKAPlhiP9ROzREurQI6MjXULGnJsNi2dFVdUjMTxJODuBKVhTwILnymeEnNjnVcjrTjcBuDP5E7f'
    b'T+y8FTGthkLRy/31K1piG6CCJU5KsEOpz9zrS8J17CrWBVjeQXR/Ox7D5AAOI7YHAX6dA/dKfoxgLo9Wz63PHnQEBiZkw8VaZ6vk'
    b'/61NLnebxg1eDKrAHVjGIvlaU4mmQmpkAOkWdMNlekzkr0AWzsdk3ZKEq3iLrEq7EA85voJdxekcNakiYn06otsRJAVcr+0TOdpl'
    b'NcgZACo+7v1J2YYXzw4T9ag4Fi5Z08lLAPe2h8kAMRhvrynWTKs12ZEM36xKs4gQZ++vNKbkGTES8vVCGw3FWTRBubLxYY3YFbFo'
    b'rXJ3alKp+gX+SE3qz6/oESblhzZfilLBxpKO8JVm7apTFsfi2N9mV8cuOvr1nM+BcLDZQuQiT5Om2VUOXi1zDAwgvpgYH1fPPTF0'
    b'Bu/ucDmhcDHM3wopMrFZ8im+Gsjcc7rYN2X7XhNbCRooT/Urk1YAQRH5Q2Kc6UQnewwLXFju+KnEwUy0s8R9WORS98EZLRyh74VV'
    b'Hq4bklZuVNDz/Ib1FhmQ4ur0FA7tjpmJ7fFEY4he07tAL9f7yJbBOkwvgMSVKPdDsgrul/5csGLfATbJmI7oxwEy2OlvdrMSUbTW'
    b'kAU0ODcYdKNHSo4hLd4WLdBGEvx29qMaAV/f02y3UAiWZWdoszxch7bpLbRZIkAhUS6bolxq0EPHw3AFn4Ff7A8D9eQtnrIl9DDG'
    b'1/cr2TT2PR2kW62Z4DrUZXs5UUR7J12gVfqnRgBNyOkdWYWkER3oMlkl/PoVqvT3TzD/lx0DXm686OC+wrbvdIAhkOlqbSZg7VyE'
    b'TCok5dJ7nK/Bh9UhQ8hJsPDKJgE1tFmFVSyQ00AVWnIDbaCyCV8KGi59ObixPuQyZHFT+30lL4+ZO5SBWbJDwPe51iHTgn+/2Ps0'
    b'7sk4JdknGbKESoAUcTbAcIKTCKqxc9SoXM2OWdRlFjhUKTVdZe9ZQlhVV3LPK3kupYcJ+f2QBSPb9rUNKIFKKVNN3/lsvi5twOhK'
    b'4GS4GFZSIZTToyViuyDzyzAdzbebIXmlkrpLg5O4/NO5I0smN2RMnmqJReooU8iFDyB7AZiuALFHWx4JAXRjO+G0pH75ijxr2PSZ'
    b'm4R1REG1l37wh7roYUevyG2RR8TvcFwz4+fxwcNhMaImkyY7yj4UtZmOKGTt5B5Kp5VUuBl7KLJkeoU1PcwYkA+BvXHPgaA6sctF'
    b'hwlMDDWntU8pOOmtQH1o0X9fysR8l4GdQS0aY92dIizOBqY6IQtoPN+zJWtg0LwvLnHtOmIx1rcECXDaLmgLcW4zOSuoWwLci/no'
    b'faYr/WKbC8/7oUJByTD1rvMZjWKJweca9pQffwFhFbsrDJaaoTuodpY1JA27zllzLb9DjVEKnGWpOOyPQPro2uywskLGxVywMyQM'
    b'jQLmnVibgwwnpgLRuG+2Mk0KrkTcBkrHUGymA+CmtmpaKRlRqLG+owv661cGXgEwVGOkTvOdwch8zvk22tv08yzZEYsrp5jqFh8+'
    b'bJ8LWkVtod6vLLWhwhVdDSD/2umWBSPXV8k0XFo/c3wYoaIxeGK2jfuJw2bP/0z7wbe5UkaeWVYKcomSq/Y9quhkTvSYADHU4WHj'
    b'moAWTksO0YRkUX1Xv15oIkQdeN1psgQSZa+s7SPq3Xrkc6q/cRBaQUt3nk7n+4Q++S4bSdTbiTw7qrMTcftwzZbUs13hhV84d7AT'
    b'bwdLGy5CKS5X2dsEi958Yq4+z4WxaGMTn7IratLONRuy09pbcaJWa0Q6qW2rWJSJ+QbvWCZwFH1x66b02s3tLRpK/vyC0sBpkhUH'
    b'Al/lO8BgW98u/m0rjOsC1JbhfPFrV3afP25hxUyhze0D3VWrlgiq45Q78TYytOZEVz7EbcNPzYUwiAALTV0eA+D3thRzCUkotQrA'
    b'9bUzZoC+wxKzy/e+QQzpdOSL3a01cCmW2afycTPlDSQmywo4koY6YUPAuzXuh+JwGN+51JuxIvFGq7sg6igOr7LXe8aargsIpU9K'
    b'SBs06vf+RDEoW96JNruH8jYMfNerwc322xw1IUMSv5qzD2Q/ktRumWAP/BY2vevY6YFHDXgmW2ROLov0fOOsD6VlKOF4ZZ+e7dAu'
    b'XxoTvaftXQvvSrPeZB04QVhrGbgbIswTkpG3JhfW7xtJFRNGygCBE3cf6n26c3lR/vUrlFeobwqL5kMOJOXl/YdvRADO0eMCamUE'
    b'jlmCHEMQQ5R0+Ap5e7LCY9cqzXc1pl0wk4fDXyq/xRFXPW5A75clwyeSqlEUX6hJsVzfvjE58JpzASprhPFoJBt0iUDWR6ikWNTe'
    b'cxmi7YjoeNnuGBtls1zX09Awdxvo4c7MXUgj3c9NgOicaQ0ORVGjr7DR57tl/Kbkq+7RU2ycbz1ba8Pw9u+9Lrkbkahy7WHW6dXh'
    b'0nobQIfXjy9ciYu565b/+iMr/N8oK3z+9Vnh55escKzY3FNu3x4eXr7/xr9DdrhZNxvAzrf4cHv+J6WJg2v6z04T12/4n5MmPv/p'
    b'2eI/XuBvCRf3F7A55p+mi8sguRHqOUDod9LFv//MB/hHuvg/KV18/ovTxaVEXgSHIU2Y/4y88fXPDiD/nbhxcvIwfd2dnq4f6eKy'
    b'CTNz5zmo/5C4cT0W/+5x401iUHxi3lv61waQ+1wUPOoKgqJYd6wdvzNKZn5o5Z7zR2b5X5lZ3tc/I8T8/v0h5r8TWc5kpJCLGg8s'
    b'PzU3zB5k/srKRKNrFor+/Rp/Rab5mF/h3f+qiHOCCogurr8fcf6nkeY/A8v/sQnmfzaxfHNltoHneb8Tcu1h3bnBQYbUw7A+SjBH'
    b'WFmWzVwtwRwevgmHSDDHobNsCmwJ5htUZigxKPNp6/AIhfISujuGkp3Zgne0XlOVjgtrwDA3ZQb5KYOzYO2vCPOv72IR5jR7rmVo'
    b'W4T5K6IJbxgnEUd8fvUTEotb+ZSbEA8lfZ7/wUDz/SO//Nd4c02yEE9RSN1/VJ75VM4biVmZKY0eHm9F+W/mmd9f0sf/exHmr7jC'
    b'CfV58L8Cy92MIkvIJpBHDZRreyeyyRsD/0OzwqVUyquG+w/753cyzzc9+RnhahclAfjxDDZ/T9W4q2SwORexEhMfXPeYHMsn2Fxr'
    b'tGSw+StxrRkRSYzo9fo9GX7GJ69RTM1c86/XVL/y1WuemKhcc+EvbOJoiknUNKWuBMyeYWM1JfBY9m2qFtg0d5oN/sg1/1+Sa+7R'
    b'oSzce72TTP/2Ldpuo3ml+4kxr6WKX3WQh2Gxw8fymAAfZY+eXjsqs5GrlUYorsMSeRhQNBiPZVrfEaoFUn8qNbnxsmhqfgxwMOQZ'
    b'9NnNISAON21idLFeiknpLAhS27Ck4ysdGUowsITMk+zkxScMeKBncAVeivfT2PdabLrfv6VkOExKcIf+EVv+Px9bzjcvyzEx9O4w'
    b'xwTJtpvu+u2ArzCJ62GDSlqv16x/dUr5+Isp5RurKsPNMv9ManmVI/KYnP8vxpaX/TN7/V+SY/6/K7bcr5cCuaA1Kg4IXnTtj5ED'
    b'oThcqgaTR+ylX/mALeKP58cfhViTLdKARhp+I8td9inJ7wghmd5i5pqDf36LzIpUdjOm6bOPzHpq4nZ2N/zI3kO27jWdqBo2TDFI'
    b'Gpp+PDMb5rOdMbQkqmwjzu1Zh5I7NuqdI5v5U3PoWtMN3KFf2A+2RHsGau2kHXYJxng37EDau9G5U+tEpxmM2fuNDQOvMoDB6R6G'
    b'DFWpdBlpgQT1VYgWgDxzqwMFrzlsAcupv1JBwbxeMSFX3DI9xtPCDvSevYYsatZcV0M19U5G1StomEKNr4DzFrIczcG23S+hPG3G'
    b'CG07bx7dVjPy8nak+LTSi24o5qzqKT77/PwzLBJoHbMZ90FlLyO+c+ONLvCiIf5vl9vQjuYh4zGJJSFr+7uL99yh3mf7DobePypH'
    b'zjG4CyuvHqQjcm6PmQPCw+vEacdMXaLXLH3fsqc0NvwAe4aM+heVYpi3QPyjgNk9EFZSSuvEyrQApD2gTloaXLEAj2NKYD6wt2/A'
    b'NDLqgm40KK5XzfBDpKZTQC8vhwEPItNNQi9XsdK/vVTbezoabDJSbhFl/rbeajanSzcII+s6M+aEV6BBS+lAxT+wDA3rgihEiV7X'
    b'dbuPonmanuFiHKuhVEJAL/YafGLCCoKZqnl3ERtrz5RMcZRxWYpH9F0nGGfOG6I6WpaY75OgTRVOJ7WFSgDAAaL9GpJRJHqs5dSa'
    b'EGVZgm3CBzrZ0YnRSDIlDEfsglG+IDY8OGOjNMdIWxytquwHFPq9f+AnVzlhtaQtqSnQbNxfA7G6hpKoWHvPEWNoY3i2IFk3l1wW'
    b'aa3EDDpeKyJdu97EkJ6DNwemTQ3TzhwcWNeFh5pdkeJ2Sl9ZLELpoyu94nKzLd+qZEpHBcDMHnryJkngkZws+fhUkZBvzQRtumP6'
    b'/x4gL7u+9s/Ts2D+VSHQ8umZIsFXm78Z/gKBsnkUeSq/f2ut/PmuxMNkDH9FMDkBVmUrUr7+q3LK0RyFKclyyjvhRh4f9GtOOQZ7'
    b'ljySxTn+wbnkM3LJGfC35v1RNBO6uQxfgdxkmt0YOf2RRk9LeoNTdFTbV9/bSZkmBk13PTsPDzHT+YaRQk0mdHgn+6ZDEhzZyh6M'
    b'tbR7Q4mgxyYWRm8zl6syVrt7eVmuFS0ye2ku14EUd1SvEHijFWRIQZ+u8bfrgTByiLhiuwZn5PHDnBdlk46UAjZtbTZecQKweVf4'
    b'bvQXLebBGB9HVN4jIRFOWyBq+OH8n6YuV8MPwiipvqFKQ+Z7PTeEtd4kCh+erFeFa8VunMYuDLXXEv+YZ9CC5Gr0UdpOa6Zihpap'
    b'22O+6KP0+JAhUkx35mzxJhZV5rUP+fuPh9p/4+4t3oxGH8iQd4eglvtVR383wpLwimb00g5eeZ8ypD0ZO+Mw0GUVnk1sQTi1sKyd'
    b'JLyTXwv19BP85GXD3h8lA3SS5rq0JQ2UciBDjYLaZ0eyOhWe8l0t1EcRfG/hv7Joxv33/STQCaJXCev2grfwUvRY/FQ/amD6mQTN'
    b'/Z2MPULL33bzfrAdJES5BdvJSwqjIToPJ+lFTZC+GZcWxTNajqXuKFT/Wx65aK29PfT9nzWViYpDYnFOwrq+v6NZd9AerRmR5szo'
    b'l6nnp2oi5sYe96hMciKaXOZlQslCbPHO7ZnjgkmBO3X4Geu7joyT9kNJ5KYE4D+whduns4WB6fumNWJK0e24dI07xgWBWeyokdMH'
    b'o/twupta8ZUcif4hatOWxTPYIlIc4S85dJ4gt1Xdy/sQGbNd9KJhFga2HszgKJJqJMg1pHBQaUf0Ejqpo/BCvUbR9akJ5m46JYOi'
    b'Yo5mGhs9E7g1imS70TThMozFJswsjQCpYzOJjCwe8PSxnoREjQbzIWfqpofaHP7mLyS+nO1rGrCVbNojq8807TXRtBNsFNze4oUo'
    b'75NQJtNbNbAe0FI7ZofqkPJ/1syGgM6gsZxvQsxtQAt+IwJdraYTFtGYC3v4aOkFliBSvmfWNJwiBG80HVudQF0ulbnV7G270gHB'
    b'TzV2iEF50P/3ZFBx61N1E1ESKER0U4goqkWAsReyV77GTfyhPZ/kbU/NIq4dSJxQSmModv1RZVuaHMulh36AXQW1UOLYGbZT5Hn4'
    b'J/1cnvGCiiCN00jkYYdFVxSGx74tHVevqtw0VWJgBRxSKR3h9d9iazHjyoKZEv3SiPp068gVwwoTFTJD93dijTjUoHsqLy3SC0HI'
    b'vXPDsEbKqhx8Y/xu3RPyAOBh1uuzBwDg+6cXqB/0rSV6xuK9VEt2jOtsRMDcrFMgm+qP/y40Bbzt5QsXZxxQRZ8fIIolY9nbvGqd'
    b'vNNDBM7Aw5ON56RDRdI3dn+HrR4x6TdzAYddVvEgARnWXOj8Et3uMFroUwXd+EIGbjeaFtw3N7sorw59+4sL64XoIeV9euMIjBLm'
    b'c6uDmBR1LocGClY7komY80yos7Z8HPik/RBmq8Ji0T3XTRhikvRWJDOi5lLWTmQzIsalKIgtUt52mmrr5PwJm1s5TjurPgwDql0S'
    b'iYmFYocLzxqusynBJU7qtz00wAcOtFoESfMq1YfPrOXBDjJOiGrQTaM6H56yYaXmexNOC/tL13bA4zpWIDGPRp9uQhTAVGPhtmKx'
    b'4wJ/x+v7BgkV57AiN80+Cp3AFdVvcyxrdR/oYmNxn3b7TTJXMhozJJKLF9WjCZ7NRVurSv7iMQis4YFx2uWXGvvAwqdKvDMmYyh2'
    b'CWq3fBMJVy/q4hnDTizhrCeTeKonjDS6Wtrw5FmBHUHgVfccevBxlxVxYrh2IYdWm5rY6l8M47s1MxUyC5Fu0oc6mWoJs5cEx3gi'
    b'aI/g1o/6cwEIg4j6xRPswROE8n+n7dZvo5nkbth8XWhyAD7NH4CKIcb9VWrN0CEclgxCDfrKGfQBNRQRkO1g59okmwdgoW+0c1nr'
    b'n7jVUloufyUTG7iC1X8AuGBXrXF1a6IuenufjX+CWJzjtvRqQw4DM9TSCHFxwGcHA1YpfYEeCx/NFp+bl6RbIMol62xoogG4qNE9'
    b'Q16DZQ25WiYQ0w+m+d29+S0iN/dGVJgRpCUrSsRNs8/DN2Wlf6iDBUHHKS0nN3XrrnVd6AoVhMspIE9f5vT+3g0f45ovaWKFN3OR'
    b'ky4KMKVOW2VB0zPDYGcNzamO7lYSts6yiY68TIO6zwQOkPcQVSpgTQyuxsaxFT8VRzJ8fQ+c466heWuUWRYYdYsKMY0SRZd3z95y'
    b'52B5Vc91v+z7F285L60AX+xcSUA5fNL2oMAHLlLiMSxX6Li+6ILVRH6kplKBun9siKPWPHv1ndRoUexKL0bU0ehIv83R+I7o+Gk8'
    b'dbZ3heS0nghZhsWrWQQnq/v7BbWaCamezvkVbrury+xxP1rNWBzfCRNDnyPkfS/jk6mF5pHnNYbcsJpH4xoZ+zZqFUy+NorUDFEM'
    b'xeEZdqK8dnpc0+h5qkEm9zaKMuNmYKUQZnqOjMOuxGptN9Gx8Cbl0sa8UHxZvWOo6EOMPh0hSQXzZ8rM6MSIO9SiPj7HSPElcjfh'
    b'SmHjOF4gEzRwuWnabYYmIwOL90442Ae3/NtYy7XhqsoCWtrXCELaBNE0fXSoM9UmXK/+ZG6sqvfPj5VP/mf5jX5HqzJj6lyoeLad'
    b'xMwNMfdeE0Tj0D4YiN2yiJrQW+P0QpTzVEsU2ozPOww4317fqiBiwbZ5xRRcYuGnBXRDuaGcKTZ0VfBEg0pgD5cwBTKETR8PFvlK'
    b'mSu3ETPsw8C9ubenK9mycK81qbwaP+/Hh7hv6R6GwiCoq7HjJreADr453rTfkrZQrQRku720Tvonub0Cx30nsC/Xo4OSL64vsfZb'
    b'hdMIP+ooczmqHpPVgRWRMWaLsEDuFvf6bc0jqweibTA2543966ck5go1wnuarN1qqVZb8ee2I8jOPSHDWKQO8EEmRtraUeErmoaz'
    b'Jixkb+Ojit8RgUH730CxAmt8vSmvBPiN1d6mRxWz4hdYY+KaTuyN75aFO93y4HhKLqJXMK2JWiXaeJpoQ3sjAID1Ia/C/bzbe7KL'
    b'WnO7WOe9d8IA2x3uN4kOX5VXT7QYj9LStfUfZQXR6atGctIlENNRt1h3hDWMns31K4kLaUjLpnoUBjia3v/awcjeSf4RiS46kykN'
    b'KgPVWSwtUWbbopbOrMloZUZA0LvnUtL7EyOx92wWoPahCm4pPHj7G03qGXjVKYEXtfPaebIvvDt7+N/hcKDORLlxwqj2diuI5jdr'
    b'WNiLAmmvzMvgcVUWtx/kUynPx8YMqldZIftoXB29RngSDP1mNBurROR+7MrKf5Gte7/8fcrc8jSz+nClWrgIF8NFiwM8yvuCFOw+'
    b'Qsaolq3ELbWQsustNLnh2IOlO4r2DmDi3hO9iwTXaj8jSch9ZIBUcQve89VMVclmdN4Caxbwo1bQW5mEQ5kgqchN+TZ0b+tqQoLn'
    b'pO0MWJFq7lUVI/Ym9PmsyFYTlUoML3Tl6iHFMA+6MqhCjIftG7FVDh+7JiNeLIrISgGWgom3nhhOpWCiSivr+1Az3HtNeRkXcg/m'
    b'GaJt8PlafrS2pSJ65HBXgQBgZPWhfLqxRg4oDZTqKUn7/IRSOxQhL+pnVMOppxFVGmIvzZQanknKMn9IdNp+/1cmGTAvthsoycUZ'
    b'zK3D1L0wqwawAhsc/QSDBgyl2ryNdeQp/UrvoYuS71mI7Hn0bxzbaGffhcDJqRobKV1qhUUGB/NBbvyZIk27zYvXBqItTtYttf4I'
    b'r/Yr6a2jxWIl4RNd570+TW0kHZg+ymo3Qkhj+eJOo0nt7AhNV4uWjuUCs4BR6fK8JBFdnNltJH2W9MBW9w7DHYOooWbLMTOrENLU'
    b'X8vx2c7uRXh25s4RCcLSdx8Z5+YsCgr97tFx2k3Owh69TqovWLB3to9MCnSiD2gtsGWMUzJ/jmMKR5xNXdT5hL6z7Moh6iPdpraS'
    b'kYuS7633yPh7C4hfPZJN6F8Uv4FxltFNRHMRywLd6rtEfVqTCFv6lwlqRoAtAG1+WDuURN4cZsoEhIdkxdLnlBmpzGw9iurvEka7'
    b'bXNj/8L4TvyIBUBo2lJgFx0/glD+z4hfe28h9aGU8qZPbZRHFyS8iWJ0Jl2mmJYEWLuU4SVToCzW9H3EQGVGrCKockwXhq8iClR2'
    b'ztgHOdBJzji20RU9MuShvUcgmp0QCrasRpl1Kqg4ocuZBYEUDGLjZ9kgvff+D5tAI8bHtbNq7BHEd23z1PwAJQ4J8UGRuABDaDMn'
    b'tZQ67Z3R9hQZNGLob9yRHfRXnrLIW9xV+TTlw2mhzEAWSMjkJ++9arks45SJeb8tEXH5clTPsIwIJVlAqGgFrfMVMErqQW5TbxOp'
    b'JYJz37sA4squCoCc6LIUZ38I5DTM7niiC6lxLLTlOIUxEq1+xpoZSHlQMNS4bsAX36V/Kyd9+t3lHCpG2leCwyzR35M2if18xCUA'
    b'DFzkhgnCzwS0m5T/yryqwbMURHwCk2fJGFUOeNrDXKcsclE9NIywQgurzVAo1ohCq8MGPd0OHB3NzXpQbSTKiQrKpcVVSdfoUmZO'
    b'1JsJWXoLIeJbaYQahRGkyQD9noexdjDr35t/5MDK1QUtj67gSoI43gFSDIwwYwmoUCt9VKBeIs6ya4YRHaibovyaXZ3Vxl1joxHv'
    b'gU6GQjWLRy5Vf1DGyM/+rRyYFJnOIZVXt/6miuqN1XK1b1yNOz+Qk7Zy6yfRvnkcT73qRtMAc1Yyl3zYbf65iydXrzcfyDcCszaj'
    b's3Z5MPeOEQsekuptJAtoYmZzdm9ZfhH9cj/6UvIVybIICSC+r1dnlk93AjkNRfaH8EncMb6DbEa8j4AUlZqBM5Pe/kkfA29si5WB'
    b'Jke2ZJfZGQgZGYwD8LdascRNvrvC9sNKZSdPczTVUFETTWL7R6GXwbXsTBMf63LH/fP9rqYQVdMXlwJhLbHnkKYXs27lGaJN6N6k'
    b'WNIIkMqyw9yCaBUE6IneF02mUz4oL7z922c6Cp5D9eVNjmWZ84CQT/VVNUxZFVMN1KP6hJINywRuxQlZl3GsPqpkF4q8G8T7se/y'
    b'axtlDm1pa0nZwKFHeC/dZJQ2fkK2S1hRN9ajKnzOFRiSvrc0ieCvyeG0e3DikoEdHS5wrlz3/ZaGfoUbgvdrGcNRvJw+5/rKhFea'
    b'WobDNUymme8lDQHfQWPXjH7rsJStgUDym3IqIgsRCOVbKUtVT5i9mcU75fDdjEljK54hL3I2w4+649iiA0/kRlTh3boL3YNs6bC+'
    b'mxmVRw9BGmnROrlbdFgVI8x0yevy92FjIotBMU113adsyfFDDdy8xYMIhs6oV+fN5t3Uxi6zzQ/9nhP5z1uq9YkupGDlfuM7F9gc'
    b'ptF97a+eAYPXZMt0Su1iekbtXZ3WDValb3oJfPphpESNVhGi2zUPW+QtcThxtBdb8vQAkOovg/vKAvBqUFv/duNnnVouUZtfr6Mk'
    b'jAulu7rBRU7nQv/khKUNZyqj+bjabZo33UtcjpxrhuEPdOZdrEZkMqNabBKqhHt8T0buc2eCqjqq6R1/u00vK8sc1cb2GFgyCpW9'
    b'1XCSjRKJuLezJxFPE4e1YwRKijgEW79RMXhidLjSJAdg1HrkIAnBSu91WoL9lSjkAcXsFA1TybJHylipHFiJFABqX/v6IGk+4nL3'
    b'ZdEjXIA7lmvLXxlLg2f6+H+pkLaRyiWpDd77Mqkf7VAIhGu+EjUuzQOzaC8+LsGJDoZWqDYX+VCpIzmOd/jnS7Ad/ngJOnw/XgKM'
    b'3vdLINH+fglzdsJE2zO9Hp9/8ZkEeCpiZUAMTqE6VAZ9P5jj8jmqkaXorGZm2RWqdJxHSE/47aXYK27m+Ah2fZtPWCX9fb9O9S7m'
    b'Ig/r/WdKiRmdph+vwcXox2vc9stryCv2/RoalX69Bm/DJe434nV0tH3+yZcnahhMF5fNO/pMXMVkaWK96M43Y3Z3CQzJqGJAQ7Tq'
    b'MqxoaXwdOZ6kvOBD8yeVT/7twrSFZjAJvv/7XrTlK6zWBM7+fEV+iu9/wUL4fsX78zvKQcJR/n4pR9eV+/N7YIG+hFJXvyIbyBMa'
    b'9zAhvkZblQtur2EU+vw5+xDHfEEdaSxMtGV2U/iPQN+WSzd5UrnkJV7DQlkMPGAxKNC/SvpDO5/Xu2p69UyDRpGS/QN66Jiptq8b'
    b'S2lgLhSqk/XzNUn++PGat/zymtZR/3rNe36+pmAQX68p+gwumD5+WFi6rrz2vlC/GKZUYLxNEKn1CLZWGjf7uDIASbwU9yWs4p0g'
    b'jndp8C39SgOLzm6lJ5ZBIILnWFo//wYKDeWhd0sP1HXhAqtjYBiMJJVEgDVim+HuVLhFBN/qlYEoK90cVH75JyZOJ3uSZL4by4lZ'
    b'IcMyW3Bdac/Fq+23PXNvWXRYR/CKxWelmdgjRYOUr3luaABlQCNutPTAZkiVq2TqJLO/511S35giUKBX5nozbjMMGDEs74Rt6GpG'
    b'JfqZfNXy/zNU7uYkbl09Ca3VZ7zZi6ePNA6itjr8A6eaoRaZIaVpR6Mrv9QusUyLJWEcC0THXFc85g1D31WasYesM9wBlW93VOJB'
    b'qIFLc6As12SSpiyEXvsWKPbmZbIKBspW5tklYNpDEGr/JwCGNGsLFAHlMXDR4e4WXW4KWSptjk8wYRe1PDO6iZcFl7uy0wY/BSXa'
    b'Sb52FRDVGzO62y18s/NmzosIwq3vzOXmrZN31BHbg1V+TBGv+w9qmjk82YYlii7j/ezbVHvik1AAv9/IdAaKkGZ2O0ythK1u6QJu'
    b'v68UA+8gIP9wJqabFD2ylazkvUp8UELgiOEv0NUVbFsL6IZJvWxCJXgjvt/rCG1dZNmrPWSTWbZEohYNpwvi19Kw8T+4x1PvB0W1'
    b'fAeatCG32bOpehj1WB1FHOyhLzXnV6jwOxRKmilftURF76LiaYZXNHrmf3r1+tsYmGgljB2oPRCvkwSqH1840HcAUO2dZsmhLGcX'
    b'nmg3UpKxy0Ug+b0lNuLouz/+O2oRVG8YazNBDZM1k7YaI3taO6u4/1Uf+6Wv5cUsrVz6MucYTVAYo6orpDEBFJ4ifrsRgGTqIke5'
    b'W0C6hFCADsv4wq/wGZnBwipYNfmbtTTtoqIYTde96aICEYH53oeM1TQg2t/O48ygeseFyRJctfsOl7m9eH33m2M8SNr8mFCaGYvY'
    b'ODR2BIvwNZbCZmRpE4L6gu6/JnGnT0LYJEDTUGTIStkZ1cbKwSge2nEESG0hNm4/6DXvY7fkH62Dyrps88srAq3CG7xqYsFXjI+d'
    b'nxoEyszn+60d+oIt5Oe4Y49CAAP68r49vgmLLVDbi/YnPRFriVI4driKwAy+rM5UxyZdm1JA+TBvAli8w7rJamy/A0m50eFnfusH'
    b'b6eRFdTp7rJXmfpNhmYItqf7b92VNMwNL5VbA2n4Wp65yYFXyPYIUxSAJAjP25sJapLhtmzXaynUhzwtJ7gGatxuQZcS+0bKfK3N'
    b'3+sOEHXvCIplrIyy+HheK6f995/Za69CYm/0CtA2s6ZK9JoIV3gHx/Vis6I6etdTbwyIqP9OGXc4ss/SjyxhTqY2+P7vOrvkc2+2'
    b'b4hC8fUz4xgSDKCOkqFd78MZbze9SeT6vKLZl9E4N0edNs1C1FgugZ1nHkP+dA+0N5/usRpI1OWKa+c9RtsfaTBSb3/x5hGPdMdH'
    b'r1rYFxz6iWJ5bJpS00Kdu/9CzaHS8bzDAXTekBWIhNCqYbiNGxp+XAZj7nAlXmadGurcH3/mJz4oC91orlhawJhvK4lOOZHx08G4'
    b'jPO2eNe9BspbY7b+jvQVgXJY5naz8Em5ojYh7hw5MYBuUl56q4B6iq1AkLtslTMees/Np/tVZaBfxx2yiw2FXlfCv3H1VB97qnlx'
    b'QH8tT6TT5ZoQtzYjBQTcCG2eFm1XuDskcc2U3BDL+eqUt0yDED6opD00SngO7CCULqNlWAIm4+4cWbmoCZW6too4noYgZdNtNF2W'
    b'I8+aK6yxw3noefUIJLpmX05iwugPUIQycUdeHUmxPPMx/EbSn/XE4DPAN7C97ySz1/dPqVlSx25q1xplNCoU5xXNIRxrXbObrCj+'
    b'MpdohaP3PQFkRl539KqbXc3ninx2slPYg74lP5zXse/HHJ/kVt+wbL27CsZ9rwyZH18K6uF7FRcPLBA7rlHkxhPoWTw3Vy48Zo/4'
    b'8lv6eSk3i6djyezWkXiPtDxMaembe6W24AiFMdJMU6kcWWWuk1yurkCXMiMEAckA2nHbywXaWTijV3RvCBFEZXuCtrmoT1tNaAN1'
    b'01shLTv04F+5Yny5tXEuHPtlTTb49Tcs/6hqtmOSKZx8jCOQpRQvJ9/xQ1TyJ02jKg6Lq1nsbIS0MiuwIFNLFabJrY1Bpcolg6Ul'
    b'05HkRaMV/jYtv6RHL6CTWWMw7r7Q/nEb634lrkhiikkrJPdDOnvs6ZGtGCV7KKrgtxxJLe/+kKoQJfaZzlee+jvLysgMyXffC398'
    b'mwt6c4v1MIxAg0E2fZzkE+NvTGoNYhO0xetDrcFpgK9/RWIBse/8+Dnde3vjPAqNiR1nqaAG3ZFJGpDeaLLFnsP34DZgxmkphuHh'
    b'LhdUy29/3k36Wlq62ZC/3iU9zbTJuRx+CUi6YYD5AabAIHZ/Jd8avoodMMypISjb7s67S7ZIbNS/YcWmS7UdB4hbv5mFydRQvGlz'
    b'fXnA6SMc+4p5wBEPj9rjPAFS0QRxjEurgPTzk0NGBsqChhGl5WAsBIIwxZeDkHYQBZ/ZSeGWdz7RzRAVoHJHB05bKhS9DMdVPnda'
    b'm0kRKOOaEVWy9krsxmwfFfvRoLAFY+9VNExYAqL1FtAgurkFsJ/Z2y72WAIZo+0DSXqmmfxKCnY/8bakpV7kayEVx9sFjc7Li6qz'
    b'gT6Cle6mduTSjF72czUsdjXkms526j27RhT4NOWsfA70TOxatgkRo+4s7skZv5FYAp7lhPBwMOPiYpfZ8HSimNiGnV+ytGbGFH20'
    b'R9Of+zWwYIjveBH5c94D97Yfj5XVbHUXxXaPuHAePN6372D2MRwSSeNEIueP76K0r6Y0wHszfxMtEAEKUQ6zn75FFvN0glsbIeR+'
    b'pF82uuYCD6ISv/87N9D3CNCMGDsH8IVh2h1RDjPbqRFuyfJYaAdMt80Zj0kUZOLwcvj7PwsNqpa+6WhllSXEiTWbbm0audd0K9js'
    b'UZv3eyPZs+LlxhQephvxGK+Zf9hSMIFystxQYG59DqNkAGJTDNSNIU1VrGJBCbeizUZRwdPdctKGMOGgj00XeDcXODCEoq6wOXD6'
    b'Fc3NhbZTSHMf0fIAUKxkfBeHarteMggWgyGjjEyUZ85GHN8IzRnBdeyXeQQQRbxxT0aefMcu0yJ2rih5HA1J+1QI7xuUczOX65W9'
    b'71FcXjIwFSAmrRUf4IJTqxqGxrxtGLnP/6zeLsN5K2w2NmCoLD3zujsVnfuIpGhDPA0A9uPv3uTfzBj4HqRepCNGU+2VI7TUslad'
    b'GISrGUjlu0E5XayLoGvfwqo0W8l1LU9xuMhwrA+cW2bc4Vb3/vpoxt7SrY65OVeqEqWq7Diea8JVYCslq39CSz4/4ZA5bOIUNPTM'
    b'EEUFxffHI14BUmySowJESv+3mXp/BRaO/likzxFPLvVE7JnYAUDi9QC+IZoYI4TECP2B/H8pWwJWDYvY5Qpqx95WagQv8aLF2FgW'
    b'ycn81I5V1SkXAetoTvwpqnQxqvu5xnR9IdecviBsvku8bN07U5P07p5abgLQuzIVT/RvYaUMhxcALKQdN+dIKW81lm5YvCBxFMcd'
    b'yjI+uwLH3Le7lY35fpZTbx6M/P3tRgakKezfw/X2Qn68bzS6dxv85s5ndMP6AqWJu39mZUtDYKoBbWZIzLhUhc+fPHIq7ZIVURFG'
    b'2azBZA4CLz3XxmNWEU0oXTMq3HeHViUzfe9iIkI6Y0hNuKS8Yv1PqABBKdd1s1upb3U9HuHuQQOVb4+oMYwDR6IISzfcknEzCukr'
    b'ZZk4TF6xfzMne1GbmM1BGpPvVzCpeKEdtVzETSnFZoTKP3E66BDn+ehQXvVeuZCc7NrJrHBq/0ygXl0pOFncjN4nCkXOJZQTAwhz'
    b'w2gaW1DXwtfvMgQeemIrb//m601sEJHMRVI3nIcsjCfUd3K0T5zRTQWcFLFhLXgvuBGKBYIf8QGt6kiUe3UlQg+3uygwetB6nzUF'
    b'LTQ3ts+RZQ5nHALI6JTUlX/9MhKWYzXCKJrIpaubAd3I5OZxMzTAFNqGQ+q5krIDHysq3PhEwk10l3cbtkkH5auTIMfcMLgeHlMo'
    b'VQlXERy5mmJCIhZoD7u3EODVqYby3V9og+nQNN4phOE6qrkjkatJm9yx7dBw1Re15cr0stL9znBtNMEGPeY0fuctOq+d5zGKL/Tv'
    b'oYj68QJarRjiNNUomZxdmV77gfpWKxg9Ys1t9CTVFHc/bneBEJ5MILkx3NRRkS/LdhR3AbxBBGl9YFBvxUtT1FbC9CozMccKy4qn'
    b'+m1HkBwRV686tCEJ6xU0JjOErCA7nWmlfkVyHPgWegbrY/DuNKvRDudhC7q4eKwAepEGG6il7WFyLtIN6AHaYOQqZ8xJxIrqZ56M'
    b'JPB9/zqSXDEM3RFYIzrHqxvYCz/tH3aJBnU1DA5YOjeWhuVrFlIOcko7R5WR/fWuKBwe0jXizpOh2YgARvdrKJrZodSkHjXjhb5D'
    b'Lnm0R9UGbN23eiRrKAJhNMbh3BHAYFmdcTrzWQF6zdHtwv1+WvlCHczA2XPliNytA1331f3dsCkyu75F+H7q4QNZhO+vAus32AaI'
    b'U4t1HVH003PEuaFLnZlbv16A2nMo10uCm+iYUg5d/KkRW3dBLw1HhYg59D5NMeFTO1y411WwCrGw37EPVN8vrDA3uIVDcjhxpX2P'
    b'HGIhP3gBl+JUUptzpNR0s0pvJOQd42+Rd+APiERHEvRHkVgxvREM1ENtw6UUrc1NMhArHxTaDO+hqJy8chi40RzAgTg1OAVwF5lg'
    b'9VFyddNfQycWTALp2eXoTEo/+w6e3B3z1y4uy7aqiO7ngehQq0fhqZtD2xz8xow9uoPH2cL+xQ0K4PDsNWNLRMUrDitd1PeXa92w'
    b'PFlLrye31k3YW51agKwnRdVExL2apNrgjDpDY0Zk4yfhBsB/OFJ2ONnI0+LDjAVOzPf7/TJnSOCCrRs8+gHYk9OmgEc59teQ9lU9'
    b'WdbRCGctnplltOotlpGsst3pWaQBYh8zXFb/+c9ly9godgANpNmQg4sYjBHd2KPu0bB8IBe14Ae7t4S0h3xA89nUtB8ecgR9o6NO'
    b'nWSATLuvWj4eq9+HXuv+/LNMGEUizxLB8eR8FjIWWyim6F8zfctu7EA7w63w5vWncO07J3ky72PoANxHcHg3n7G4RDHI4jOfalpE'
    b'e35y1Xdto6hXG8MpDrw0px28ZxEG0zn/4RhBM3MMwY+fbQqf/94iYjgDS/D9bafeZ6bi3bwEJqmkPDzuBV/S5lHLGOKPBVylU7kl'
    b'mwAdOTy7SPuUzUfWqoyyl2Mesd1J81rl0r+WKYsl2yadutsZrBuUyP/9G0bwHnTnazVQocMclFPR2yj/zB6KwRzuUiRpsXci6rB4'
    b'En3syJKmNRiEYUJIStfp04JkCr3PyLoZkFVzlI7q5rfDv7fFW7syWRKIXTzTjQ3lVqUB9GxcEeU+7v7Qt+hi8yGPmNqSLRuNOfUL'
    b'MC1zCliBwFXs0MY4rsvSCGsxUx0nlZFdyRJu091MNuipeXYpSIMGiJVeVKh0UX+/p2ncFkgDmhhFnc2kURdoFu+nyWnv+7xQufUP'
    b'PZApQvN6QU64tz7FhQotuChhxFvvuPvTqKsyvMblfwPubHaTNjYwZGQmxznEJdiSqd1nnrGPWuQtsGCgQGhz1utbN4K8QmRRBiyf'
    b'TenYdrgKmpXorWb1zIh1qmUTXAS8TT7wUfVMKUYWw38PjEAMenVI9dupx7utDS+u8RVjNPRQQ0l99vFwXE60bh4f53oS5gD0K5xO'
    b'hQS4O4wXfQSUZvyxT65oAKMBPtLV8MdLssaBRZPB7FcyihBCBS/t67gcsjGeHXpn1dtLzmYv0SVznVuO5OiBEfu9aYOfaNgis1cu'
    b'iAvGxIYbWBl8TqaMOt79FpNZPi+KwFtTQ4aSZhS3eyoA6D1+22t4vSlcVXBofawNo4j0aEVuOWYhnMoWiL27a8qsoNxsWA0a9rQ4'
    b'4jrX8WuLB3DDkoADpbMpbN+d6dRwdcwlWFXsdHt/2Vq58oKSMS3B5pZcgOiPHh0KqAJ4ZcwETHGMpgZ++fr4RelDoboPOYF2NiaC'
    b'Jy6KbWmSs/tNWDa6BxwTgTd49x/O5N2+KB0mZfxzlI63cmxQR1AxPhZraB2xN45uvpW3ZSFks94BpAZsTjEsGF1HzQzf/Cv9aMtd'
    b'1x3Af+I0Wx7o+uPVROF4x9ArrpbpOlVa0FKHd2ftS/MvsemUdMNDfDk4OXIfflUUXO3WM2aGRIHSnJwoK3EHylfHSMm6QCvbb5Ua'
    b'FiF3WWcFCYku5vX1oEobPw8xfdG/oKpiwn1yyQIxIc6tfsCKlKBonGoOBYiqoAX7VRjQ/uUSf2ODlJkXZHVwWhsX6eu+IFbnYuMC'
    b'QGW1rUJjN1PlMHZqp8MjnOk1TYO6PXOwhOITa/O9vvQmIa4QkJO1CGIerIRdSWS5gJNWrNhk4Q0MM3ipvrgaapjxLBJKX7wPyQ3o'
    b'6pDyzmlZaIWXIzL1AdBHPjFWpHAHT3C8t4rxj9ScKAJGo23ak8UIn4DHM2PueZu7AR+0ZX5/A3VjF7mu8Kd3jgxQBDsp20YGzLFL'
    b'PVnYvnIT8VhZ2Y6lPY83wGfC/CPNvtP8QNvkHZqf2GeswbdZaWjkRLA4a64wstN6kXO4ZfMBGS+DwhMtWDpYmBIjoUK9L64GoEuD'
    b'DVMqgrAW0oP3MQFoPyuxRmcB2pklW2HUFW8RzJRgAaegrDbnlCpIOpfUAJFMf6hxjuElNUZq8C3OjT4sdyYpQoIazJiFXvgn+HvQ'
    b'PC1pzqLLApr5i+NRfFEhc6x27jIFukpcLbFIoIJ7U5+mVT/4m2xKdMy1ydTYAsaMw9oQCB+no0o5wJp0LINxWIuY7SM4rDzj7xZZ'
    b'vhYFE42RJnSQpLSCu9/RpG2ii0feQexAtLNJw/Z6kjk6jNjrwbnaYMALwp1ryc98jzDdoRotqEblTHxuFnpvteFcCEElDfC7k8RC'
    b'Ihjs42NJDQJZEaU7tok8LB4HAX7RFCDAVa9MvMXij8XshY5MgeynJ3P19/V+0wgGhLT4v9BxOpWgZk8fl52vH2yqX7UvV97SI4b+'
    b'XRXff55BCVKuD+OSEdxfqdC6qcVMIaEz3ANYsQmqhnyvGqNJ3NDo1Gc6yhAHNmiW4T4lDmMcI6OZGhevLNeCnKTP45N0CVmv7QS6'
    b'Y+ABsKLvuna9j0BkHqqo+SHDqp16DEXef/51I6YtnDou2xcxjXnUe5ZXIjTe3aS3CD83Zzl3+x5yFWoNhKN5PxkKF/BbEG19zjSM'
    b'yqn0hs1MmZPSbqVTnlNKTtqZqs7j1xFN2l812IwF6l1R2qTeOGWw/r5Hj4kEPVGJ7Tx7oqg8BtoS7Eoxe7Cht5FZZKVJ8hCxN+Ap'
    b'B9z16GxaqbuTPzUQ25rpibX2/R05LDkLN3mNPVYf1xOO1+s37e/v+DYnBI7Moy10dypxiHaf20u1HdOAuvPMdKSQ1ohqPZo+gwof'
    b'dUeQFOAqYLpxxKWe1ondvpW8VNO8S1XHAHSK0uajDA/9HeNRkaY8nJKi0hU8U+yDt3j8LcdVQqGzoyVEnY7mNPWiSlce+gAxP09E'
    b'AuUu74Byblw6iPrIxQupXbZB/WbCgzCrK57saM1NMJOt+PnFFontHuDhB6DOSIVOag+x5tutoCdHEXZE8ubMriOlUxxo4i9FhXWw'
    b'5TP/TMc7f32zbvXhQaEuIJSM1G6jGd1p5jx5maySq+2bl0k+vTr7yRJcx/z+uky+9VQQe3xE5TE5PAraMnPI0b/kzfDCpxEtUasJ'
    b'S5iC6a7nKNCjW+olPshYdFQyP/6F4mcQWA1PmNN8/NUK3NzXTtjTEPJlRtnCsiNUJKW20FCLBx9ofgfAqX/ysfDUOBRIsrZOqCb6'
    b'jIRWoP5+C+V+oea1lZ5sKuOpr35qKJmNGTOFbvPeL6oehiMR0/jjzxrMCUlR46iCb4v6zML3JAinhbvdWl4VDUOjdVv4ibiufEzK'
    b'nrB73ZXqtX4eXMjHnF4tHlyQ34cU7RHzCYI2SMVaUcA0KoBlq9vmE1VBBOXbXY6j59ziuXFMit6ZZ+UqVmm6m5FjAQbG8EkqW957'
    b'OKxrzdkxGceamJbl8PVPO4T+IomPs+GWLFFluHRGIamIm8meSO3sxhRsOA7JYHSKzmRdsFmulU9uVdpyamJItGHgE4UNndJzPoM1'
    b'SB+ePf/W0Xp/t5/UKKsj4SwUA8Z3YJY1Pz7qxN6ig48Ub446o38PFNcQDOre41z3IDIUru88BNzZU+AKvev2tI9LBJ83GVOO7/Ff'
    b'//UxkLsgfxhy3QOmyGhrBkbbuqAC0Qvx/fcfJZhCZ1+MRkuI8aJgsPIMkw5lwbGZeNPsgzHyMAZ466rFeDOvweTYuot05vZ+voMK'
    b'nxZN5ZGYP2Yr/lROm/RwGamZZUn6QzYK2SSOSBUhi+MaeXOCA/aZ1KRTP0nZmIbi82GVkhkTfgv2ZjcjyrgJj6Z88DHQzM/5ac/X'
    b'3XU4kpm71XTNFuc6naXT7UJqaUQIIM7NsS4lcRsZ6/fLFwZOeOS3o6TR/MffIEf6lcPv/fMQHFKGf/yTd2368QUZxT5fyLn7uzja'
    b'Q45TgBuK0bBVlSF/v94bhPkLw2XfT0zIAnTlXeP7yxck997KAfP5ItbxV2mDKO6ZDv3j3/Bb/fzC+eVFFPv+9ZWcor4ronmY3xJC'
    b'FmEHAsYtaQ3sIoHIHTDe+bwDaPqWiYsB+fXKvdLcsUvuBo5XT1B/JSPydLyvnwveVBq5IH8MW929As4KF5uDggj/W9Ojopg1d6NV'
    b'fZyK3184v/wN/dLkzu06P8S1Vryne5F329h0sOcvxvt2dx6U2+Rl9tj4UF0ddUFDiPf5c1Zn3V8aPsurzZfD3Bi44IRJXzylm0+G'
    b'j8D3Ey5MaF6Qm+FaumHLvmQ4ekykZcATOxP5iu3KGZG43zr+lp8DUd33zzHvz59DMMU/+3OYOeDzc/xgcbwrgf8wZGccU4MwkOBm'
    b'gh7BPCQC7F8v7OSBK6rSPVZ23l++oAcF1R637J1OVMCIaAuGv7s//xF2qJ9f2L+8iqyjNl0qZjdhByDwiiTBNdrnAXh7n9k0j7SI'
    b'Ho2hqd2mH2lbzgArQlezukDvlz9PCYVRiS9PhOa9vwMXeLO7HI7/H19AcPfz37BufvyV+8uLYD1pksi+JX3jWkNZQOpUCRqEGG3T'
    b'40Dbr/+9f/57TPnQaspC/3uOofe47XiToPyuanaFbjotOOwZWnIUT73+H3VvmuRMc2Tnbuj7EfOwGO1/Gzee4wOAIltqtQbTpZFm'
    b'LLxVCSAzwsOHM2Qp+vvCOb8vjC0JTuZ+DjylRfD9gsm4b8CvlsbO2b5f0Efs7zj6OpfcgBJx4UL/5vrA8n1pKfntFq7WMDiMjKko'
    b'U8gRYKFbpvo2S5nS6Nz9c2S4e7MENqda/s7k3UCc1vww1t8ZjaafoTy4HGkSxmc7cx/h/NaO5/L5Ocevx2tFZiQEaNNkAAcksppJ'
    b'Xkpmd1yRMWz92ihtMSEoQWCTV8yBuVQ+ecEhu53tE1n7ciHwRh+2WFtOKxUDb1MZOmI84Dx+/O1hfTRYMz9m15X02S3FgbW9hDxU'
    b'mhpw2Gn9OmDyC7+hVr84yAAcbhyVkKBfUlMyaqHL2lJZAiFid4FUNEXF9pT6rXH3X/gc/ftt2a4/H+tfPkf9+RzWh/p8Dus3fQuP'
    b'9ObQp04mPrYzRYWQb4Y4kIEgVo1gdxPgjtQPyOcWyf2AJVWPi7aQjfy8sOCpvoK0g1JaIWxTgYDx0D4e3N+XPePPVchPfl/Yfy8r'
    b'yv/XZYd8xYtmAjPERkByohOmE2OgrQL4TgZkEb6mYT0jWsWPuSle/mxrVLNJ9+ODqA5S2ExhLw0PIZLqirwd+SRSmBayHCJFgTGP'
    b'hh6jLQQgTIfwZe7bHUi3s8Jlh9JdR48qni2kgPhRkxQdgUM31G6wXSD7r6mzAZtobR9LAZlFwVsGxEGhL6pvR5bdFHM4B5aWppdQ'
    b'AuBgthzaQ85duGilySh4Vh2EH+8C5lpWfomEiMQEHM0STs84HH8KLCCzZF/jS27FMHv/odxKPw4Ykd6oS4Hyu8JzuHj3WOpFuRnA'
    b'QvuGKshOlnf/CN94GTWvsyB5MyWWBrU/rYVP6NvPt/rTutRczbFshsOfeuI1Z4goVHWHPEl+86UHIwHQEGn6dvPm+Y9hf05aYeFk'
    b'8QL8stxWm6agel/vHSuZohCW2voQ7gGfoRQa4Dm4p/CvjD/GcfViiqyLa/n4l+K6gFZ1Ei4A7jG/KB/NWEK+IyUkE/uCdfVbrDBY'
    b'FoPrGfwIOZNfLNqT0+MaFRCQ5VNp+0i4qWsarfSXwTwdt9OkXnwRE33ALIagActrKRIfyZpVd3ZfoqkevDhm7AlGZ3X7JWU9Q1tq'
    b'uoviiz0qARg1h+IaEGNGBzu0xpDipHuftdIgsatGqhFK910TVJLZLEhx7etT6J7+vIBhFIOaYZMaQtOQFNFeNXIRJP5p+YeLEiWd'
    b'VFFCd4u5FMbXsX1M5K2sT4NxWa32bhDS4cUrJtCg7lyEGDhJwJ0zjLlgZjbTPCFwoa7xalUbUMs6Y0CkPSYHJ+tkGOSSn9YLFBgg'
    b'TM19WRgSxAgQcoiJ/ASeBaI5Bw9kjTgX5mFII29YV0MSzRQeYabJfGnDkHUQCqBc3nN5g7kb2uelJ27CK9oTll3bUJhBe8Ih/ART'
    b'4EXfdxaefMadjk41PJTAq2rJGj2lgN97H9jApIDj3w0so68PRBCrVq+NBDLBQAbgoYGc6LKh5YoSyUdoTVPeGqNWEHCzj4RwMxxA'
    b'2jlwARId25Jj/iJK5XeyEIw3wRiRNMC93O4nPqVOSJ/CgLQSL29o7nvrkI3/kiyOpRsi9m/Z7OkuN1JKAZTznuD5tMOAbw3NEiwY'
    b'I/zsPV9IHSwNn5698ERj0ZjBe8OgUssiTIRwrp3GdpCa365GlaRSORDUdNFq/kR4fK4UGx+A5ARRGZybIKStxK/wtlH9dHf4KjVR'
    b'LKrdT4OQsiHs2XlRxUy5Yn4et1PglvbtKhND7rBvO7j6g3rpL62bY3xkK3BxD3WkLqGButZHfhw5jx4eG4hVIesf9D3syswnQcsW'
    b'x+I5Ph5ZSJUHBHurDDBkHTH4nRjVBhASA6ZxupzQCtYa4BHOG7Mnz+VKFy57r++DLEfqcY4iaWu6yfI7XFik54j3Hf/YfGW4AuB+'
    b'Z9aBcBjDlrlIZG8DM/1T+y+3XEGDGCy8/Tm3EHzZNVKiMeRb9xgmHU7qrep3wnU4GTDt9dHhxIC71vvR4UTwyCHJS9Jt1DS1fOlw'
    b'fi5hOpxflzAdzq9LIL/4fQnX4cxL2KkAuItBdSRN+RcfHU5POOmiM/so+7gOJ5rV666UzMarBX+zFD1gb11j5IQO50s5bna/yA6L'
    b'jtjU4RR+rt6WOpx0Q/ZNNdLfa0iH8/sa0uH8vsbtf67hOpx5DdPhFAP8phzp1598cjvJOEuHE/l5Z7C9DP5lHcOaGFdkx47i+hrj'
    b'o8PZdgRu1+Gkv+fac1P605wfjqgFTAI/KDC46/ffpcNZRQpo96PD+XVFPsX3X0iH8+uK9/cdVR5vUuPprIfy+w4SqdrQCLuB4dUw'
    b'QI2UY9okYUyXE+62+f2hPtahODEuXmnW/e45g8VIGPLnfxHqHLBOj3u5mqSAVDFH4K0Pu3VF6QockXGI6QDrYCE7LNvTMmSy5KgX'
    b'XvLXeRGltujF/V6DEvDnGrf8uYY04L6vYaXL5xoChTRUt83/mvbN5+ePwfgNhQtKxeNoM7rZKECvCCAgT0Pxnfjxyjd5IofQ6MF6'
    b'+cwTXt0Mkzbqa+E9AnVv+a4gyUSPZXfLkJVksu1lWRkV7wST4MII5vRpKK/uT/z7LdQR+P55S2G8hCjUNMgnPiVx+E9sp5a3uhom'
    b'LUJ3hDZdh/xcreKxdLJ14dU/6eT/+NaN+fV3/+5O1j83QpiS7xtBR+H7RigGfd0IReKfh0H8/34YYJy+H4YOxs/D+B/fyfr3Tv7e'
    b'qvpzq7iVv3e6f+70H6JwtfuHtiHShLad5PGKpZdVn2/vYKkFO69YykRSD/FuxUCRhg3lWLO0CSgMChlKo3TqFAzva0jTQz1BcsXG'
    b'LbVK+OQiMGOU7koyipoj+Kplv0OGteXIYAjzLn4KpspRJIPtR0sTBcu7QtnuQK8tTvOlkEaUppRu/WCJBsIbvogkevkA1gwyuRMr'
    b'4I6jaDAdwsEQ/5Vi5d1TKwLhaeHOR3qfRLh1mDoWrwI1NIOAipSXl9+gbF9S6NGFbJPqmiovS4ayGEvX1B9VwwPj0rCWPvIORRDr'
    b'ZBUgd73I6pu03HFxvR/jMuavq4n84zofckyp7m0Geo7mMXJeycTEVSS4s2qdqFnbnM52yEFBONVlXhyzC5H0bhJcl5DJHRh8wLVI'
    b'ayJp5HajC5LeMwJEW8G8FpApfSXWRVG2pc4BOOl7v7rS0w8N+mSTGY+PYwoOY/ZcOQDQG5jDlWKmpNMZph9fxZjbvyPHRFaBiQn6'
    b'gEGJ2+JdhBGq6VCzjKXLV0KHtIoISzMJefvii5b+Jsbd1t/UqoVACT71dl+1l5EzWP8W/lUcfkinmhSrrdr3/Fm34UWEZ/p78tvB'
    b'wYz7gO6jx229UgpjQTjfoqmxcMEpQEw1ZhIrd6tjhl5GGKu/mgZSYusjUlWsNzro/uJLV8KokOWjGh6i83k7Feh5GdJxMTIda5t6'
    b'mN7nCmYEjjPhqCJtXdQyiNQr6l8UqwHj3yC+ybCkeYtZgjaai1tdJKf1zfwTfpnRK4rUStCA3st1V+mTTUDmo8zYEAMOKCK8x6VX'
    b'7UShNdjC5gj6DzqKayfAHbE7l6Iz31OSGYQaj28A0FiUw2cHRLShkPeix4wdgEjFoCq6Ke/4PhqOXYZYkJ4jn56YlCpm6qEheni/'
    b'yMSD7PSIRY/ggFFO1BjFR9e2svIgGRTbUQVkDfQjo79u22DiNVDccIltgE7yfQG957qXxfmLJ1porHsEHOhyV/eIFLgQMsq2MxME'
    b'XoPGhElVS5dIejhjLhtQy5GE6D5dGpWtsfABAz68r7dKUYqmpelSah3zQbUphpUl2gnveOcb7RJAUwQ0QT+MrJDfmY8n4vkopTEl'
    b'3KJJRV5ANfW+9qgrh/XM0DDta6krjYlGIJO2bg7aFNtBZkiSMwdx+7ZNrwv0mPOWbdmggtfcaEdqlmif1JHSjBUDDWFSwyNViqCs'
    b'YuNAkrEj0UPwsjHRW9XYZC25QbiQBH7k8IUG9PZM2od2eyCjWelvbTFKuDGjBMPbikU5ljUSH0zBzX9MQ0rMPF+RY1xmJSRDIP02'
    b'IrcrKCFf49jLflpQafyuNA+kzQCnBK7CTeVTRNXYvt19etRuhvgpDhZ7Q3Cb5fZ09IMUW9FHzayRMA+W9n7xkq/lPQdKHqjE7RNd'
    b'zGymA2EE1sPe0FUw4dq9BVyNSTJxyEafwOYYW8cqMCMjx3KegBskk3JlMqWU6CJ51qMDBC7xLO5rJ+lzmrbORNABgkDWSxSNH8tG'
    b'Oub8e8KHXYFWa1XbaAod18HpmywLsINKhrfNh5AGEnIh0BdmnEGA/9ELNzJKU+dtS33TRhh2BgEDK04oVaOVBicK+7mvulTaN6Pc'
    b'2Fe4EBNg984DBqhoC98omqsLEib2NL5LNrIfjCd78kI2mhI9pM3gNUKbs95kab+/QJQHNbDAayQVVPoBRXs8zACYF1HOOTD7bRGM'
    b'f8GIWJ+W9f8yZ1ZyAAiKmBGH8yG7mBdPomuCGJrRIzON4/wKt/Vl/DgL8wB6QaeSO1hzHar4OtgqL/W5p7CncP/dl8B6oVcyE7WF'
    b'bxVSxtSjprZCaXPNtrJlV6shLAGz89PPefvMLQEuyFRPL3V/aDM2X94bbLibYMlYlxnMWx+R9KNNCIVredIPGfZ0+/yoL7wXeOol'
    b'kn6GlS9gmbsgi/19zkJemTl/R0B6XAsJOkWKRgzuw8Rib/TUSxjgIVqPRcQxSgML+R3/sIiHyXiSTDU4mC8r6j3mmMiXYbG2Ro2F'
    b'/P6D5JurulwDXaEYtW5CTBf1yHYoFzF4kaCslgqP72Ad1Dk1oYxoJSIjFBoubwfRuHAvJBo3U3DL1aNjhznzC3or9RpxJUDELzo3'
    b'3z9zFGySZXL+HSXAQCsYJnULW1rgfWeHuzGhSkos1BYz8R/EqnNdMKCLOfmKqZnSfw3o0zqGz7Pm/kKvdJuwtOR65ctSTWxSHdkj'
    b'qbZtqRZVQjU16lt2VAlviZGz1ZGQl9lMPSMdTJv0HxinxhSgY4MxzM1CZQIQVeJXlgmwz2gu/aeZ0v893eBNI/j89xzm/Z//I+7q'
    b'ik4FunVkn4YhggtQwMQcN31jrDkNtUJ/GyGEbWUZ9KqDgJf5J4IUmxJoad3L7rd5uC9GcpYF3CKV1OAnzo6uCZTFB/bPRI183JMl'
    b'dBcCc8Ec8LAPpv49Dsrq2C2cYfiXl+BgNyaF67gNl8ybgQCjlh3nwML+mbI56gzlaNC0k+EqwihTqxhQX0aty7VLyZVeLvJymBur'
    b'n5qZ/T6PmT+5w+D7oxc2DLtTlDUgfl6NiCR5jINMZaAhFPbJZzRgG2E7hNiHRU4fS2OpQbi1aYePtyA5WKt3VuM5vJhl4hZvcaOE'
    b'8AEMSo9XVjNttTwq3pmPZ6etfhGuqYftTTg6JgJxzSaLUzpepKTNzOzkp/ruEUrCOSPjuH0ZZU3jZzIKaA3Gte1SZnmRyxqxbJ+X'
    b'tSLzYERnkWQnmHiQEtn+5lx2GBxqmcelLySD6/ksK4HV0uzKg74BdnSmZs93YcBcTEeJM4VhWl92ZnCmMFmv3jBGHm8AySyRDSmZ'
    b'QzS824SIQ6RJv3AaK19nhoQX3nXs5GnMfTCFMwImZ8jEgWU5EbcKYydadLVJJgkTJlBMO635tNX7P/04G0X7BABHwZnq+DlD72Y1'
    b'l7xi4+CVuY+f6Dp3UFQRe7PFMYPLyHtS3hUSe3WLhO6dbSZLHPrkf9mv5IxcAdywSdbQSKLHAK+g8H9KiMojc07iHIrfwpfuXT6i'
    b'M5rT+0zl2s6Dz9Gy9Ga8jW9WGCtVdfabSVYNPZoiiSkbELwng7TK2yTO69CxY6Q6rP1yCo1nygsbxZE80uWjf+uCMNgtiXFRERVM'
    b'IAKSg+/Mdx7FVi8Hzou12Rf3CJ2IZqpf88istGjCE5U3sAKoqz1tiEFMvLxhznQFRdzfBPNUayCwQNkb1sTC30x4NUECfhkb3ILz'
    b'AYm/5+lDI5RmljWZMRZk8r6qb5ol55gAQABcAYHo7VaUQVHVbR7218ak3dI2Csz3TeFp9tgkyEpdWCtZVYgeenzMbpuERgQbLctz'
    b'DJKbecvpYFBMwlYge6s0yBhU10isKk3ztqxtLINsdOTA80VeheQdYl82qML7CcFKpFRjvcNTKWdkJ5WC9UL5SD/ijTRbR8Yul7vy'
    b'8zGik0oVAg1n+fKHhFrPbCmiPRDJ6lFxE4GwgLQS/WrQcOZyfQaTEkM12eQZNLee6ghbws/q55EgvP0Zl1FHFusFqZ8NwQUqdI21'
    b'j269RPS9EQWsE2uPd2q6jtOWV4j1niMrm6h7IdnnWRnVJ/zKFCltlN1IEQXCgqqCiXyJ3YNUHNrGtjd6VXTYEvKMQ2nDtds2bcDd'
    b'dHRx8aYP7rYE2V416z5C+Jte4uGyRqe1cht43zmzkfU+OSe+9Q2Uo1WxWE3UROqleKe35fA6k3tvRpqH8VzwrzPjoM6Ql1zUT5ku'
    b'+8m9vbX70nL01bSYyZNqF9XNTxUQmSABoqMFOIL2t1GarDSBtzmNUM7+uE0Coy41KSHsdwMZ4UbitCT3e4x+KBfn900pCkuA+sRM'
    b'7iC7ooCGpv5Oq2PG0Ro11LsJQSsatPQe3t+5CRkaLgdHJ1pE0ZZ6F1i1uTsY3lYvIXgV4HQwEwrnRa2sHi2oTl1Cf2vHDhAV/kWq'
    b'EePfRcNuOoucpOkVTDRWewZv+gu0aJZ11YTlG0uSH6Vng0n07nvsxuFIRYMHoP8NkBBe7HQNzOeJAhsP8xuHrRpMHJvvAP/Eez4v'
    b'86AssAm0GINfz5oaotRoqJTImsAPVmPxkTU1aS8OWyPygMaFunviqHDPguagORHvC646x2Xsife4t96T+LaBdAWi3V+a9dtqaz4b'
    b'AlbF59eLinO72VoDRDjwmhmBB30HE916T4v41+YyUFuD2SIfxIj4C3ezaf6rtoCZ0LEet4d8hpXYUo9cwFfjtWnNTFbwW5fvAHQV'
    b'EK1gilEpzx1fwhIW6C7ipBWM/0aHhxwtIJiYCJelEQIWT4jAjUxgUOPbOAYnyx9iVumptPe+LboKu39mZQdF7tajEgB3xhwoRcfl'
    b'1wytNpSW4H4NSdDErKxszgkD4KlUkDGINIhiXNDJGDrg4x61AuYJrwI5O2plYBPoMWEG46scAWOI9WMmR4veGfDrIB0ix4dLdfE1'
    b'jic1or5RGCxZnbSaS7xj7AicN5Z41y7uZk0lnD8yRtvIoQRp+PPiXVRf8p1UWeWRB2l6EZTJ2VHdCCcwkbq+5gft9QI3LgqBQfPf'
    b'55iK0Yw53XTaSRKr27jtxUso9I4/p6HLlMdXeJceh8mfsh3RLHWvS1Ka98BJMCNCo/WNSM+JlKZaGNmR928Iw8PZ31WkHCRniu0R'
    b'pTTQQZrcFiPvxy1hW9gn76cBp9bwDVQeV6A3H13QdwepJ/xvND9GyBcg9yjZBT0omdVPzgNa+OyM6Zi9wVEbMT6+TMrrdD4HO+Kt'
    b'YMrUlQA90O4oMdwkX8AnIetZIYk+NUN34YslJgE5ftqmIyMjyL8nNVfaHKWHjzqHc9muMSDDDWYbhi6ViD7VSzOnPvWVXmgEpLh2'
    b'JDVIbuGzvN0EiruDPAmiJSMmx2Dq8PUYwY+WSMK8NZTw4X4DLjqpov4qxGMEWZb1REPuNiMyaFnjJDbdllKhHA28MjwX2fJFHyLR'
    b'+zK/8DCGWxiQikxkqpl9RLuIdFJO9zNCex1Sckg5fbIuWqtf3MhrqYnqPJhEtuzfofSqmshLCsMJy3+HKVgvU1UlS4Gd2EzAGeCp'
    b'JkGGCgN5+kpUKE0zoKdyWLSawGJ8oa6ejn8gSVlACJD99gW+mP3JLy4WOEN9pF+90JWyanPcqbyJqcfMfOz9IokQcp41i9x35q7m'
    b'mrs2FIAySJFzosgtAE+gOPvyJ32ZDOhWVLRNpIDeIqXBWaoJNRoMcIb2MeTTgVCRT1vu1kqW61zBNMqp4NINGb3RLgCRb3ItTFoo'
    b'IobTHg59Zbzg3AxOTdf3pMldbyCtkeSf5kKivQFirzszis0BfIjUZyebjHHc9r1B10m2w9dFBYypWKU4fmPKDBmX9ncNaTV4swAg'
    b'Zo4tSLRfeoFpXFsJ01+oO9kNtqNjQvS8yWBfbCEn1Ct7FzFirR4tJWxEjyZysYOa/YWNNBC8KRTiNzYQLJCu2YBvIIDnu1pwUUNJ'
    b'yptvV+eMGvL08SauJhHKUi3hMXkJ9Arf4viw0qqjj16qyRjYRPhgnYGc8g0ld81tsAGmhhN0iI2b9tR4+F28+kiCdn2Dt1p9D4HK'
    b'GQ6xV2UsZ/Flfso6Rd5bFWwiUifmaChhGtcaONBN78u6lOwprKHebyV35+2uI5hyib4PXrWbgVbkSOTEr/Q/I4VZ3wvg1me0S5l5'
    b'cxB7S4fOAQ5zKEt8uqULIffEE3GyaxkEKGORlFC1h/cgeyQwoggN0GNpTlyRU9IBQdWjKYS8aplueHb779/f+fP3yqfQMoYQF+nU'
    b'RGwQQawVlATc6HfYC3Fm08/rw+vdqc7sO9bArUQjFiAqIptGrtQGaGrylvThwGoSle7pGwLOCSTsnS5D4jJXH9g1tRWZPkWxQD8E'
    b'uFaP0TMc+oP3aI/R89iCBpkyRxOM5EgHP3s/MqFZZk4ufhGDDyDg3xatfmKAGmVE6ya4991KNwDVEmzHmKxC/nNm7J1Iu3tDl47+'
    b'KOIgpyfODneKYk0vYHYoHpgVkigIL1QvgmSJNlCTd1LzAZzELWHvWTqoA2Q2HTktsUpYYMIa9QPhxbjaJeUQTSDqcg69ETAkfLcb'
    b'oK9If94qlXl9iQPBZOZdOxCJFGrKEUA4mXksIJoxNoOJ+j552T2OA0p1GgmBXH2peeGlBBeB5Vnu6nsk1scw+H6GauCTlhtI41JR'
    b'wYEZ0EANn4E1LXLRfgC8IElL/MTKBs1CJ3dmeYwoTEXtLto7WFkiTnFcnvjVwu+QYcPVNHg+iDO6MLpgoE0OmDv4Dz+fy/oeQIzC'
    b'Epp8a/Ujk8zAHDH3x/QlMHdSnyK79tOBSH2Of84p4Vs8ou2bUDVMwAHF8Ow6DBrp1jGknxo7hJ1mviGGyhBgxOoqHQakA7Ou1BYS'
    b'AM68iZyTIxRAAYpiihsdFV9rtTZ9RkxSHH36CpDZohlKUV63wWvejiCHBQjuEZ/vARDIZ9C4m++wUahSCdo2vzTQ6USP2SZdLPcu'
    b'0UdLgd+TY7RKE89nY+9OMSIFdKq1L3NgLCsMZkstgLwqg8uSpcCVtpMpNf58L03NALctp0cYjIZOZLJ2oGe+RZaOIEfebAkgZRg9'
    b'ocoFK6DQ0rZCHKFFyGHV8gbTIn5F9XRDHMV7mo/WQ1fpC3u2eClcbSIMKcnQ/BRYTDvCyFhxmRrtw659GxJvzXS8KhQLXq6KHYCW'
    b'wIiMW+HJxl6mygrrS4C2HyUjAALTUcDyecRptbs00QSdb9+A54ugITOI6c8PD4nqdKEm2SnEBE0lX1JFiyMMuzR/oBjxaPfo+XXh'
    b'mmhw2wRnKoRi3z0SuQJzG+ur5NC+tfgKp+DQVjK55gKZRwojuGDNVB48mEUD/QillMFTWqmr+/0HOtqYLvYP7mSCBPrMvIE+y9v0'
    b'f4daUd9/pIfGX/mi8UdpSLn4z2/sv/JFmFj9ihMNWarTjzz/6+pE7zP/6giNv3JF4/6LOlH58yv7rzoRjq6/f/Pyoy9Fo48WUfEP'
    b'fTAynC77hsQV3bhhaJhFSGvfVA1SjSXM7Qej9iKTPTMsfWXt1kyLYkk4sdlOW3Sj6BHf8ekYvyQAl3NXXimvHn4fnX79l+vt/1C8'
    b'aPdf8aJe/mgVqaH9/YIoa4hdtxA7/PMno4xfNSNNyMYKqR+Y6t2wlcO6WW8vuGbvP2C9tle/XX0Ys/H5AC/j5xwm/Gd0koQp+tZJ'
    b'UgL/pZPE+PSvTpIqa116E5PPcMv5fyRU9sKQOaa9N1aX0BydjQmGvLZZEaFeBN759DAcw94GA3Kb0+5l4ICwWjzClxfNCz5NiRH6'
    b'/r2A2+1uUUBqjX3ODqdKzmtgqu7OSzMMDZn6I/dHe5j+jiXo5DS0sroz4yn7kYjwNYxf2jDh6QNvEOcfpQBIFr20ZFu9gwthsxqu'
    b'GCEb0M8LcWCB9QsT3YCle6OTdWmYDGVXYbZJJqkhzOaALfQwL7ptPUZ8CGiWlEgB8UTOaYRbRl7ALAHG15hWDenwt/t/K1DeP4GS'
    b'+gwZSEjh/9nI2f7qvPXfawikRV4Nt+j/J6H0fy5yviP6K1T+SySlF3IkqLLH/97I+gmb4sKS7Fhy2FxOCWMS2gTdPyUqT/oqppf1'
    b'+7PsoCad0m1bm3B21IhwXzlyD/CTZ1gzTrdaK3YeTy4wKUUDs7oFNyHw5xpCiH1fQ77keY3/qfg7/wfxF6Iuc+wgxf7EY3cO5mPg'
    b'Dl7+nw3Q8ydAU43/bwjQ/4UP8uedUYn/+lw6eH8+iDLVrw+CAe3XB8nwzlT7wH3UJzgo7mxTGpLTWBNd1xttRZqmxzMBxufgZyzW'
    b'05caVvGDlnwBpJvg8UsjAJLQcTO8mrRscByVzo7H7obHWTWImCIGPno07CNYL8RrjdW3VKe9Tdix6fj/UVpb/gh5DsmBoTYIL+P/'
    b'RnA+/4XgXP+KbpKx/ZHhnP9PyXD+H8lk/yauJqXwldr+Syb7fzqcmR4mWAkyeUfE0uDuTMtMePsf+Ye6Syz4BbXy1s7jYWqyXeN0'
    b'+PmZRy+UPB4Ff/VA/yfed/Xf9+Wk+H4fPOF+fj6/7/u/rrsJJexHIHP8FeJU3vKru1n+/Mr+K7upvOVHZbOq2YaDAWJm/6uamtK8'
    b'/9HDJKr/6GFK0utHVPP8/Zv9LzKb9c/7nL9XlcoeJEsgVDbOMp3zMt8Tt65g/yuz2X9lNvtfmc3+35HZZPv9q3Ra/c/JbLa/qpoM'
    b'c39eYIz5LaKp4P2e2StWzO9mtz86nGX9/AKNWYacgLBtCPdXp1O9uG+dzv5Xp7P/n9HpVI+rytL79FiEiGn36rbN5ohzIA/f5ViM'
    b'+78i5Xn/CHf2P8Kd/d8Jd9JGNasu+HOQ7w29/g+lJU45dRgMFgseyKauXCTbdrrkbp+9/rywZeUpXJMDI8YvmcM39+/v7PX3d9jM'
    b'P79DPIeXDsTz1q8Wwn9BEJTR/r8XBIUnEfKAENi69RHnP/e80+lY+/vITrmgc+VhvILHaTbsYOICAZ7MPuYpqDUxX2kZ21iXszlN'
    b'AfUHsWgN66EhAVMczDe+0tT/2U9Gkvr9ydb5/WSslO/3+TcSoD0kQPHTHcaCRNOAAarVLBrmL4ij00ZOvUsBc4P+C+fLKc9b3GlN'
    b'4G2YrSqSDnZ6D2QHyUJsRqszZ0rnq4cFmzB0wLDdFYD+xu/brPPnbciefl449e9l6cJ/X5ZlBvXinVSm7Uef/fuj8bRg3RVIYGq0'
    b'X0rDFzlBt5rcR5dqGkiDmPnkj7n/yrKiA9wA2fA0VyNiLEXnNANtntjA9nElIWPIx/O6NFiHgf0iUO3DBQP+7XajD08cc+a0ppgb'
    b'm8Dpqk1bBCjcWPtu/8GWJLR1/nD4gOS0nyv/VeBsf5lWEWN9vFSAsfmxSL20VAnbMn7PrXjpzXyyyJTL50syq63uGEijCfuAPr30'
    b'ISME8OW6w8BWr5kBIvKiToMxBHG9QDvv3ur+boP+PJJ+hsmUcRf71sZLhYR+aFgwvWtmjBQXbWJ/jqZDp5eQcIX5DsDejkZZJXRg'
    b'daFIDXHkbQKvEsH/MXWZESheaQq4Myoa1Fau26Vs6Qhw9uomDUt1ah4KzHffO1azI6KMYSZZrHAeWOdhsueytbnlwRxpywN/Q2LK'
    b'LMslE7ecfKCpJ1MUo6soAuCxjGaB/h1Az9cvKCIsYdOvjZOICB1njJ5Bsv99ATEjgEwzlGmlAICF8nGQqdiL7/lQXK6IcL9XIYf+'
    b'eQFR89/LSlbp67Ic4YjfFBhXOyqJJaFZw+wLBPHzJ+iTvdU7ZbHqEaDCAn5rosUh/PXCRz7bGI3MvVgYwZdB8YbDyU3ZD02zC6Kq'
    b'uGlmlXAAfq4u9/77gnAJqHVo5u2P4O1cpN6m2dv+B4GiIFkyr5nZ6Q7//tW/P6l//spyIEReNnH0c1LDjlCfZTC1HHZnOJqJZrUH'
    b'ogIKD2IHOz54RZjk6nlEYV3AG4wVX+T35/u2+SAmGbpg7b9XUEfj6y84J75/fl/pc4XcH6YE5m7TQ3V+NSww6sBgg21bI+6IREZx'
    b'3VBjN/hpgcsRM0+EgK9Dab9/5vty7s5xios4MxXFYbDONGgZSLOgZxXfd6Po6MZKoteA5JprRelkmOJX4eb3/b4C3/frCpxohArE'
    b's6snz63JCGxGBwjFnAUuyHNpwHxwXXvmL+yXFyP/FozNkxhmB4gr2RWZogISXWYQBvtK7qsG3pFz58tgy7BVyPJeMiDaPtugpbWM'
    b'LtgK7a9Cp1XBSG5FYEu3+TFiiQNLpFEeO2xAfrnLAZFiHiyohJnOwE4H2e3ytOxPsbXtAak4YdC4jDSqhgHMXmg9cSjPzXzFEa9E'
    b'ejZVX+dmnx510qrbHpBjWIeomX5k01Hmpmyxhd0FegJm7NNthAshantdpZWPXgZ9w6hHX8KPFn8JZCYH1Av15aQPDGZKBLcV2xvb'
    b'SUbkK/RPGqogp4dlMo1RICrX6533oECPGzSOYQ/MfZGYPYHCJRy0/fwXbvcu/56d7SnFbv/eAKLuEEx49S2OrJ5TFNSkjjP6OFcZ'
    b'BlfflrsPRanIoxrVYHdIa9fAjNKvuOTAWyYkm+DgQ3UO0BO8lhSbQST6wlEc/oBAHzQsiiOevud14PGlB1rDqXV7T+P+/nzaz++L'
    b'EfF2VZfyzMevbxlKE5Eqt2uXlS070tRc/oGYwWQhetmFAw6rBcFeaIfB4Hd99/HPxQPdjSPf94ZsIeds7zxvxFqMRXuIZ5tCXHuJ'
    b'Ik2wvGqewGxGWmlUu8Mb0FtCawhJ2N8goQIOBCBFQDYHejCgDiMEvnDcmEhOfxTkE7iufjrGlNhAK0oUFKjjMc/YuZ8W/oDDOvii'
    b'Zb30CPMad7QDEYwzLbet+/MTa008svBIIYMrfucYenOojBAaZH/Bw8NpPoW1DBFj2GbcBStIXoSzPrBNTFrbTtHdd08w0gsKLqcB'
    b'nGlF70UzBIWJuZ1gXuQjTl/iGPxX9vCowaHdpnmqaHvoKzH//YrIqndPdBmgx7le0YFZ9ALSe82LXKyRm4t+w4CFwefsJQ4x5IsB'
    b'LfPz1fNBy/faE3zJ+j9Aj9/lTMdFBCi4XkRek81h3Hphl5vUAnGbEfV7+NXFAgsjriFRkxpL6a3c+b7aNZaFq+IgqLR9pEYb7w4o'
    b'AP6Y32LiczGN6LGa3pY2yzHrctARXfLv8/NnqCAHqmXtVXiB1LxkLdmvNC8DWtCplAtyrDk5XiqxEsQBPnujOwgX/y3UiMaVvv27'
    b'tEHK0HYCbQT/MKoyYQlXayMnhh0jPnZCiNMP3A2RzNmejsle9YUNbzgUIQUkYtJDZvhl5rR4j3uH0Bl4KwpEdEzsUWcYcvCNMniA'
    b'+cTUwJOCTQ1HjRLKIXS4NgepJcVDC/fAQDTzPWDqFFweiVjaF7twzO26L+2Jr8I7oMzhFFfDUoXWNWvoiubiOzq7mc2z1Lsoc6ol'
    b'/yqL9P3vpUO2Nfva/PfSIf7PUnr7d4eT/fO/HE7Wif+Wqt7bR+h0LWC2WdEvhg7mtK5/zrYADWKLy5QucJDWQSbPsqG/CF0r/qn4'
    b's1MMbnJFpbfjQXhKBePu3DfogbFdjfra0NSEAOY1T6dJiYYmvqGWx2pryUC8WnlKBxmK91k70qKKDN5yPUaFaXgCg7tycrD3DgeG'
    b'1DcTI4AvFv20sejYoAcSmj1gMEHVuzg6YRvD4NvcPRsxCKpmKjJvdDEVeQfBYMWmQrMU1a/r+HhjvrHDSw4Y3i0UC7X75kNkQSSs'
    b'SJsvIv2ypY68+f0G7p/hmCWVUtgrxy0AqOGglTgumfNBOhV2TUX3d+QUbH1tGkVyjZsO2nwnu3SgVF8+eHyXSAJwuP/KUgqGsXCz'
    b'WfESGQmm3LEB66q68RMx8G8wHE6fGju/xbAxCnCCh1krWLBTi9VsRe4IoMFAWK2Gqg0cyI6sSgbyr99nPSJa1cE16L6xHu9EjNfE'
    b'orUehXAeaL5EHCeuvePG5MFYkIhPdXnX+PKDrc/bNFtMuDRz7jAV2Vkq0rs8RsS15bXFZXKLdJJ7POYAi4QFHK0/RCNKiyyAbAa2'
    b'zTphlcZkASDWydU0qQjeoV1DYRM5Khr62xcTxkKruq+l5tMSTpwhL8sRK+8Ea1KzuhhPAeLyMu0dothkSykiInvFHxy2RPUFB6Sg'
    b'S7DUFxze7RPvEetdDM5MsFvLHVKZFFVJ1voUlzsLkxXz2RuzJEmJbycFQulguj5d9ZUliWgWBMjTInCTLIAziJwELT1cZvVtCNwQ'
    b'PlCXnBG5Iel2vFk/s7qXzXvXGz4ytyuH7bS9XS9DxgJsrBoREnOHZnyDLfY8bTXEbXlBLGJawN2sM1i0P1ewRPYyHTvmt8aiXUeo'
    b'TZPkq1ILYNh4LIWRTZDUcqtBrlmztHXeRr1O4ulIteJWu0xhQNUl+Q2soAyjB80dJ86qvETUTXl18VWMsp0E2BN5RIzZI1JdubN4'
    b'y+atcRrWgEVCiBzG415MzyJevmLh1UoLYdyIlx0tULSUfIW/y6Pz61fZaqXL8LxEZttpZY9W5kz/QLrvbK+wpmhAxbpT41Q7UgqM'
    b'F3uqF48w52nS74yGL/4jDLM87YC7DqupnpxzvriGWloKli35jZhkCWtzEUDfml+RVHSyW6g1GS7ZRO/zG/9UYqi48yAx8uXr5Q2s'
    b'gW400t9G8PuH9vy7Uau6zcJ74Mg7DU91VXj0YgU1sn0Yw5p6oTX0ARota/hvipABTNxOLlbm95+zMGUqw/Kdvg7f/wiFTvmUOAbh'
    b'+4YwjIy9If8VX4PvCu+4XC07bJP9cVzumyWIrA7Ox1H60ht7YcXxTXgEr3e27DAFHuqBwIWpCTxEWawjopDie+jwgDzoUW9BK53M'
    b'n9x4icvSLh/VLTYWgrMYWnlBLX7hiyOYvuSA/dUYtUe/UA3KgcHM8GOBU/pAotol7ZtqAxHx0mwXKqaT8n5ppYDMkbbpAiWxoqvx'
    b'7vA9txhmdZhpH5i6Gz1gBGvQCzeBJR1QAPJmToUmqFoACb4u4W5XemDD1+VC7GD6OU+ui4rGMN0cVuULI9AwU/SL+9GW0zDU7Wh2'
    b'etgQ8p23vtWo57AsL047kuptJYo4of8dGEdbYsaZDW8aQwnjypRp1CfK0Ah/UjAhu4sz+2U56Jh7s6lJKg0RXHdMIvqRm7d6o64n'
    b'RSlgEj6FfUcCdJkWpAaDsDl45xPIOZpa6GaHTt07R6mytq1v4h1hm/QnGjX05SuVlRXdCyjWlCixjYYU8A7TxLBKk1kN1f87ymcu'
    b'tYFcHGKjNWDNYPmZvkfKiKA0RJoW7TTCO2pg9lAJkxCIruO8LYeUpnb49xBoULIkIgxfnUtyQGi+h6z8W5yy2NxxqFd5hM9WIq/U'
    b'vYf7dCOSvvWOJJoNNrUeIQaigB8LUlYf5ZruKwsSaQo+6ojqC40sRAlMyq6KMy+xvhKnOiagSK+dGq1/4B2GHzsFgWGf4DJmWcQh'
    b'2x//IEPJ1ac1ILjVkhO3IEqjc7l/vfSO2GpmbfKW7ya3REZ/+vmORhME6+NB9PvPWd4wWhHxshltQ//pZTgS+/HlTZ74DgRrw6tL'
    b'3OQK5yc3LyzGXMfn/jS1aRm+4BtAABpML0kKvfcl3aqDXEVNozPYZrfvsJ8GZIgCf0/zzEJh/uqWSFh5IlIUTpcUFDDmqXVnuiq9'
    b'yBvlEDDjie7vGHGYEx2Byq1YlPR7yTkcLMkNOuBabguOPkZfCHia11NBv+JVlK4aoIiJDAGxeER85OZh8palzlu07/t657irwJLc'
    b'klHUACkNCBJruWY7ahUoECLr6kuU0qOg4hx5JhljwV2jRe8L3s88djRpRUoumCcRh/sAhH8+K5QYYmf7y6ZZFNMrc4w2qGy2YxYl'
    b'Q4tI9/CjHbss2o41Oqk0p8ZMtvBbgXdYF0y6QVSXKA0dW6dDu+EaAlWH/fcFtVBRtCYJtaEyCxPtQXSwY5xRNWY2bUDJBL2Dq3Df'
    b'ghYJP3tCjr6+UqlNUFZpgWzDIyFMKiwMSxu7eZSSeQExeZfzMWUBirB6Lkwk6+gZZgOsKcPa3tq0eUUjgT7rpuf0e+pY3FoRvlzA'
    b'6N1w77giBH+xErVKQ0u1s3ebCzBqoovS9NtEobhLHSVxiDip8UZAXqGUpP4C+OhW4tpKxG11LTfGw4lTTVtrLLLwOkREEL8lFt7b'
    b'Qu/bWa2vhYfSoErWWHjUkOXYaE/n9/tm4FbHl1aPzxZxnJvgriw0onZargkXyh4PsuZ2pDHuiG/93lyFY6jlHiKegFmZ/44QYcC5'
    b'YliDQULQtOWQco1F9/33WnQYDb9zzMRoFB3f96jvKF++CPHihVs0Yo0N0tL3lifK9Q3Cx3v63TAwB2iGd12nvEUQYGtRvaM+37HI'
    b'TFwqjP/WwqiL8uGKWX6j0CGZZHR3cxFi3luih0OOiceIxmY3FiEfHA3PHVMzOShQFmcTH+EtWPLTj3XGpw0xZV+DTYyXvmec2S/7'
    b'6jIbnhEuUV0DmBdneKMknbRyo/RB32ZzUqboLaZfxdj+tFz7kBado7UkGLBZgVHXsEbfxx7+ApaqCILfns1SQHQbAs6IJYktEjCQ'
    b'noMBqP/1e57ULaN8592S7mIY6oEoBm1zfYhEP2Dv6BJhi0EmYylWkQpuRxU0IAqw5LEycMEpBmelWzLMWFyGUPNk1fN9Oa3Jpbdb'
    b'NsRWIMQhAtDkjUJHHAhkIHxR9os+Uz/e+qd066qEZ8wCNjPZMXMNMlhG2nBkB4m2zUsDjomwKxIiVnNbOgnRgUJ5f6feHyffpUcZ'
    b'kXCL+es6bVqEk3HwiiGEzmjaq8cc1ImEJMa4sLac3L7bw9bveWavooM+axZ5yRz3VCfucS+Q1MpREorBPhEVSvZaFuTAQxbMFpq0'
    b'eIoINqnWaPIgps6JtU4evpMNPEyjz/R/m3ZcjQWniFhKiQX3ijtOjb3+Wl0tG0R1mjLvB9OnoznOR5JesmPDkOdebjiuEQLQhoh9'
    b'0BPWNXAKywqQ2WkmbXdfVELnAHuP6xAweohIqFWHfL1HgRbicek+hjboH1/rFbya6R+5oU6TcVGjiAFUh/Yd3XV4LkMifNFcn8AD'
    b'jtcw+KggEEk2dRPkgtjVtdNFE89JJuxSH7YO6RFv95IkdUTOd9eZFCMECNt1RAFjW219E4g0dM9G9fQjh48K2pIyfeaWrxwHnZML'
    b'l4rCDofoFDFxKyAAgnOFcSFVQPQ5ATCibxsw/YFGeIluFW1Nkg2JNcfAqmifXjdDVHsO9RAO7YBkIapBlVGzsU5vkFM9wimLHe/a'
    b'5osf9hXmUC0s3Bg6y4XRBMOZ+wB72UZGfMuEgxAZM0vxX6r+Dyv7bWabxwnW9Q7Dl7R2Q4MrlUIbzUACs+vMf/dsGZh/yoQEmyub'
    b'rat3X5iTzuicKm9+UaAO3zJFAWZIIPRTY1ES73QToqcUUCQ28OZsNizSpAI/iEe76zyTPwyWfLt09K2vaQKql89yn2G5hR3QpfVb'
    b'bLtU5AMRrDW5pUJHtmBCbKpnNEWHZO5sWMF+kWkPeu7d90t1xGZr0VrYqDy8h9Gy/f8yOnFwEgGAnxWuRqZPyJY5hTnfNB6bAG1V'
    b'EuDOoldCgTQguI6TnM2LBayZREW5NXg4iUPeeCCVnvjLRd+09oCS9SGTDAdsUI+9oMs6W5FxwIVYoCki7ZWyqyzUI+OYOIVgEJg0'
    b'r2pwYaNMbCpx4MFu4Kcx76QsHDU5uchE0pJL78t3nCKDWNIx9B248NNIZXzT0J2mwr8xjYITwdo7MQfGf51zpWX79Z1j1OFmTvV2'
    b'0eFzQvSevmk6jbHpbAQ2DRJRHJo6Q9k0OJgd5mYjCAnIaDJo2zE+AN92h6NTzQitCfTcwn1IGrnNnVSYLxz0zI95l2q+AEuPtv5n'
    b'vnCE6TdUBDiTd78mseerh/tCmfVwSSMnZaSdMqbFSEht3sNFzO66vPFV7Dh5yDAwa+ZbJ6wlIWQdkzlj1whJ1JcfKvB3Li0h832g'
    b'lYZP4DKBLGEhOBLfeVEj+SG7mJ+WL4m3EDxRA0LvpLLs4cOF16va3tW3SyVXQzzwA8p/wRPZvBq5T5WlwK0nurwCdLAcim8X/JAI'
    b'CEl5xrYEofcTk4ejnO099ZldXvgjb93WOEMgkDCmuomKqozrK6CXGlUfrnzvhrhjNo002SYb/EAbYiBr62JmnoJzhxylpKauide7'
    b'uTLjsi1zdB+oYaqrntiLCi3avotSmH5xpFBvlaHK46KAindHlV+JY0SIIfw1q6/3RUl33CAC+e5B+87R/1jfVmwpikOxeQ+YcSax'
    b'rzYwaNGF57kvbQy80VLYvrIXLPfpSVbTNI4n2b4w9y2Ztoi2AquJdd0wv+3GSpV9I6Nxh91fOQAv14N3H1F4xSHETUmDptD0hQ2K'
    b'CwmhFgh5yTIWD5iEf4SiMdBrI8J/p4BrlhFqfrHlj1WXT38Rj8QWaUVqL/kHEJaftckWeV9lhTEDsyUs2HHBi4wJb3IKOXeF7cJx'
    b'UujPpB2yP6QsWWOB1wkHZXy6zQymcU6M/ptJ2Jb2GRhznqGN7LbfAJqlA9q9Itg2kkL78wRw4G2JgYlMNoHxSFtr+UWEOJ6QqvtN'
    b'KAFnL7jdk/JQCCmO7pa1V2ZxRBUXl0CjCWkJisgZaVLVwtoumq3WMZxy1RZBT8OTce/whaD634ADT7c+3ZA9xauSLE3iCCAMHCdC'
    b'cASQVFwc1SNvQg5wnADRqtcMOJGGSSZOTdPc4hhjck2LcSsUwjVxYUjxmZeQ39VpzpwamCBtjm5lbBVKOboohoxAsR/BJdmUfFkB'
    b'7fPfw/P4P/8bsKk1s50PXokKiNI6MxDw6Ptsszpon4y+JOmGdtjAf/62kBTfwKG7C6O9BTM4kBQE2Gpw7tt1Fq7IKLCSD7mbnxLk'
    b'YbdZU8JGNvTRyPptY8Hue+tzbjtW2WnUYhLBj8qEUoUZ7AimxiX9IWNK0iuHEfEswZcHGypErrKJPcD+OSxB4GZBCfedIx3lsHsZ'
    b'7s1FpUHvsEbzh4EMD66y2RL6hoNqDEKFjwD7AGczmi5IgWHLuqNHDauAcYzLBtLZeTU38S90BKv8lLqLmUpJEJYyiaQLLQNJqkLp'
    b'lNDNXI21emK20kHEovTYarS6oSvRe0lndd3oFzi7F9qVcU21I3BgJkc3ngg2ImkCoMjEorRMmgY2waEcKMQyDEablQs9VxE1ad7Y'
    b'1vwGNps7MNv8Zr3vUlfW5xrqoqo3fH/Q+Cc41ZzfYJpgiuOf7rhPvtHCZejnH4Hs+KU2bw+4ygqNRTC0kTXRAQa5Gir6LGhAqK4x'
    b'DhZkuUuflvzbOygwmNylljyCby7dbe3xFyDV3481D0Sb2b+NKauYLxOoa//gNA7gumlNdiVLRcUkKJ9Y9Wyc92OP3Eh2FHO4DRjQ'
    b'Imn2AD1cueo5hZfZumjVA9wGqBeDyT55o9Fmrnq0ao77YBjiWA065BsT8FneryCq4Kse+mJRBZkSJmBki1d0bxvQpMbd20u8JiF6'
    b'amwzaLNlDygU5dyoDSg4kbN3+UCQQ1h+l/eA4qTYKrod3qKDgQkbAkY7zYG48wiT7JgxoowA5iVK7AO9x+z0WPdgRsaxp8WyP0gx'
    b'MI6Pc6KCf0We4rPqabcBBotFft/lh8/6tMgl4EBHOxY5JSnmeCuQRhB0cAy5n8b7toRJE10sMo15xbPBAsaSLXVUOT0tfaqa74Ld'
    b'ifkOyqvLq7QtkzKmmDsgzd+/rR4mYqFo4Z4ZqxVY9jHanrDxsKkPiI9oYaJVTF8oWpgN4QkWc2A1QEeg4zyiUVQ5Rd7jKekyzVQ6'
    b'TFSHLAPepuoJ3aB9+bbZjTbQi5yA11yxbl6JHWPx4zDkxbkBPmqsD/MWm+f3NicpR5T0LiFOBx0GzvK26jZGD87hJfJ5nCglaRM+'
    b'vAWV+O447kvjpCMJ7/3yQlO+ctrOEtk84MBJXZFWcwtbrWELQXF6qmJ0Z2nVdZsT1Qyq75K2AbhXAxPhgVlpVy233iEso/h5vSPi'
    b'gq4Y8troVPD8yRiomO6n4PlYrKhxFF3Sd7IBp2jZJa3MHXFo+OrDB1+ORPhldMXG5NwUfBWPpxmYb0ETsl7C1cgSSRuPuV1A35PE'
    b'd2QbzG7wykZoEa+UkxBwIYrRsW0xGsIQ8HSjlajZ+f5CFiymBItrKx4GIrnGaAghuNZNEZRwS4eVDXyi+4nNC4JAMSfv7+sI4RRa'
    b'W3SUdzAMu+inDEV7+KYPVMWbywfL5hapn/tx3Omypp3DDdGlhw4y0qX2bdCI9ujyOpX++gR63oMqdUXMAPHuKhVVTVo63ivZOrCr'
    b'MEk/Cb2XXr+DPY6pZcODtTyfBXYguxyXbCY249wIN7dFIAboUQEvRiDuS3Ro86phGcOdoI1vlHQCcYOqS13pc3NaZyiUt8wvKoL9'
    b'YxgmfJp7Gk2qUr8SDvCnZqdD4QoFYKyxY2Fj8oAyf0kcXcOGr69P67IZpuQDD5mUW+j7R+QV1cR6MKUyBDHIqLdRCL6u2XDgTvkU'
    b'W41V6sh03gS7cMwEBllhhgKOrGJdg+UpDn2hAQNYdTcDTWidV0Egm/sWLhkdUieMFl1+HHLcG9pCdyHNXTmGl6HFvem8gDvHAYno'
    b'i7wjCovtV7T435utLUxWLntwacezVWM5kp1Fg58B4wqwuSxvUTKo+yYyas4TlrhTAMVbaJkmoJ13WzaPtvW7ydydH7c7wEiAEtl1'
    b'xCQUSFMGYQ7CuYZz5pjygqtAYd8Xr9R4ARiGM8M0e+6bPoQvAnRmxT1wI+DWy74zsUxgyYeNdwQbIcDwXcIMVA6SFALHk2uwj+82'
    b'WVqoLENKf8cEcwZu1PQ1u7Uk4bPi80Qe6QTWosQLQ7jQn6RFU2iNBF37LfJ32lktRxpyCAZtJw7lFftMS87IGA9awsCw7ISLH1R3'
    b'SW4R/WmK7f0t9/auQBpTruuJvdy29lBSrgDmX+T1sI5jqBlVnqmOkXOrLv10OWmb4yaMO6FfXFUbPD5WXMb1ZSWDDpE6jqsYQObs'
    b'3Zp+TTqAOhJjhsppdpysx7qGJnJ9StnV6wSzFT14kDkdP4wQemKI7qCADpijAfEKFOnRLNqM04aoghTVJ1DOVLwOIEAMYQGUHu3T'
    b'QyfjcGwhTZeXae0PT73JjspoQqTN2CX3UKB/N21WiT9EoAZTFQTel0Ijx0Nud33h48b48mHndGNnfA+GSNFIN7e9mk1DfHnsPFPi'
    b'3F5yPt1QbRg9j6FA9ay4aSxlUxeW7wvEuC9Znn3dynuZOZPaK4uxRM1SEX0CMtcYQi2WzpAmx7dQNw/CYdIap8gZw9qCCEsWF/yi'
    b'0HzpiwVXTVgZRWiV4t0HYk33ZcuPRiJLzgWtskzSCXNZKWSMNnz20RG0lpNdcD6CdVqRI6KFvpo7/FG6L1K7BKQeEDLXADJal0v0'
    b'HFuIaIk3YR1tOi5HFPkH++gfER4102Y2LWgv+UKV/ARVcQ6C3okLeSYwp+Az3+atnhlgoj2qk7llHtagVScCmUe59o7ZzeSLmBW2'
    b'NaohfViFw1qryOy/g9QqyytNJXN2ar7a0LUjo4mGBLOiMP7W6f9O6xYmBC/21KrWkkdHlZwWqVhsXeig6yhQMc+P3Pn+23/7aLt/'
    b'GPt+WOMXNGwE6zpYiCpQILpky5RjrwnK0PGk//HyIKuO0XZviMAdR+YwnIMHwabNWdzvC/fPNeDU/PwG6h4/LyDA+/0nbI0XJnXz'
    b'w4vk8/MH1z8s0RagVE3aEioc0pYZc7pg4UvDJOjvbjZ0/7DpmTMXUaWr23eC4CeujsU6ICZH8v0bzPW+f0Mn01tM7+mtOrPgeJUT'
    b'CpndxRb+/Eb//o3sUp7mio0UM8cxVeSJZWHudE0x+u2BgzuDrTS02wr10T2p0zIocIFgzpCs6dAvl7eyBTug3C61jZQ2/b4GxeHP'
    b'Nfb4c429/lxDTY6va3BbMMbCAan5Tfj8/Ktg04b7O+LAed2PTi4F4BKQr4yWj7kR3hlVyO8LnE4b3Mbw7wXCALZjPDu0/r9/Ye0/'
    b'VzDOzNcLTLG+/+LUP5c8v++JVBy6bwwgTiQyEvhmA4c0x1uj0HB68mHw6tuw90Kc489v9O/f+FBgy/oPKbDAr+807T/6LCdySmT4'
    b'Xq4xrK2kXa7W6XH7YEq1nxeW3CYFclvBeV4URMWHjLv9/oWoyN9/IZAS/QuBUUPK7/PCH00IaSdCmtuBj2CMS8ITSda7466ZTK+J'
    b'HKOGm0+vMke2hJ07I3yWm0O8JUR9WRGRSNAOlIn3KUoYHetySI+E3sPL79ReCkmnn58Prbsxlp8VPiWB3ZB04p5iNIiNuzybPLbM'
    b'dEh2fqAevPA4EoOZAEpiBsbkjbZWaFgagd5RQdZVxvPbrJWks/n9CxIE+fqFwX34+oVhIDoakr3EGv3zQhXzB0xEDoPy56wSR2Qt'
    b'W6paroyEh6zw0MFVFRPViguVSMone0wJ0SigyZyQfPoZC5/jkULNAPD3HLHrpe64v7h17UVo+OfhIDIpJfFUDRLI7x3lhn1fQrqk'
    b'X5dQTYRUhf/Y1K+NfqbEd2h0uU8Mdw9VD/Sag4wJZbo5g9hXPzwVk4TT3XzLtkDM/heInYvOydSuL7MOA/1N0304U4lmHs3x8O++'
    b'jBU1R1oxJC6AApQ5ogp6ZaSrQ1NZnxzCjLB3jZmypACTeSAD9uGKe4YhYojct/teESal7GodNKQghkhebzPZ3IpDUYHHoNWSWqPK'
    b'xHN9eT5ID53NZFtPnnmNs9vRxU3EMdyFQ7SbsgrFBpjUgUCGIgnKqCcggkuglRcnfgeA+bZCSdmRV2ouRwOIjASKZAbaDRI5QCA8'
    b'ckLIDc4R5ogBZOhXXpg7ab8I/0A6sh7wBck2h/yULfu9nBNozIbvACKzlZE68rYxArgd2En5cNNlj7UwjwpxGeHp3ALIJsFlA209'
    b'PWpx0JYg4Zs1pzSIp55cy9NR+s3y0h1GW1a506iHaFBdtyqCrkMSHOU33o1UUEYxl/8nbszIgmsYLPsuBHFtUClc3SvRaKnuz3AY'
    b'n+3mUhKoArw7PWaOvvCo6gjyhG6E8OkzKvQh608IsF8YuxaNKjkemnXbRPni4DlU3FkX3qvab16rH9xwzwqMHV//NkMlS8D7LmFf'
    b'lCqT/7elMZ2tiCswz5TEZ2++ZbCFg+RpfrtFaGw0voZxfKyDBQWYJLz6pjkSDyl7x6bh2APz5JQmoFukXf4w2TSVYRUqwVYmCboq'
    b'Y+XEFeEPeIlWNXD8AOQKeHlHVdBtARAS2jwqxWRcdSPTx1KNAXGWWxg0dbwMU5tnWmLvBBRZEK/BRvKpxJb+J+eOq5oxCLvvlu3q'
    b'E2OKeuvXuvjOu9WoBVa0+b34GsIiIZHaYmRspldr2FhS3nPakMVFONXC6oCK3NXMkNcAMzDkjSYWtxAURU/yE0JQbyfZ7F075zC7'
    b'JHbsnEZACO0lK7km+0b6grFzUJOQk0Vy+K4AiWv5zkHsEDnAPX3ngFBYgkEEroLZIOS2kJOooMmgyE7fOowjBqP14XsHG2FsBHJe'
    b'AQ+cKZFvng1X/sy7P+IS7w1dNU/y6sUe2z9QAjQUc8uahbRT+6hyoVvBRo42L27Qw1n/oC91dh0rvdk7lQpVV/Fm2JQsfzG8lnq9'
    b'9EyPgGzRaXhfRSV7/3R/6Vt362tKM66g7M/0sznLitknhXmLzYNMlCQRhm8eAcPQkk3+K/gNQkFsHhx42lv7Lhdlow9mEsdVSMjP'
    b'+Cyui9vRv4EU03y8RzDdEK3qmR8fEkYSx0VGmedt7PeG0YN0BCH8SWP4et+3AWrmK+c0buFcx6cdIVsFWfhtE/fo1WQMHVbXoFTb'
    b'AiWwxWzrxCmE9gETtGibgdGlW3hvQPAQSOMeVcsWCyPjiUaW++Zpe5HVnWbWRWbeCwqlmrqmUKkFBadqZvLsLg0fYYyM2FwvvgL1'
    b'PwbaGDJwb3DJjlbtGLIzoEpsNq42EfVCRVwTuQrekXnXDKTqRgcvbJpwfZcuA82zmE8rsEnPJHbToJ+99tf4j2lrLylZVGk+qvvw'
    b'pXyxTNgf9zp6Ei7WAB+iMTi9ycPBj/etKwNCcvxOZl0tJiVvR6C/n8cPD/HiTKLdfeW+CuWlW8PvPUZM4gemDieOm7cZtvG9tu+h'
    b'qsEX5dDwTfRK2bejQNQW30SsWtqaw9S5qigrTf9zbiIgA3Kht9uq7yJEvyS7ZwGjqReHxdWNTt4G4USaUj70Rejv7xhLtgTxZrln'
    b'prp9DAgZQ3ofg7oZVZ4e8A2rQZjApsoGqG8oxqk81ERomjP8e9DQX0KX1SjwwZ4x/zD0p7n44sl+HVpyBJBvB17VCbgG3V/gdg7W'
    b'Fe6+8T6n5+QF6iBNx5tNQQDi6EZMy4mku/rCCLTc02r7AACHDBLTCRsRgVZ8UqUs76BczdDyg+sghE7XY2Y7MUOvJyXE3v17JTr0'
    b'x2OpAtsJG3m4hsOOns7voFZdVyrT0+8Vyc2bEzSXSyN8L6MgAZVCRYF82WQPmDvKn9cpJ+yoPjQ2sSpec0c8i5WSBcWXUaeGk1/Y'
    b'72EMI7X9iYjbjVwWzuYA2O70ySNyneGQLsYpSHAbemj2KHPZFq7WCKWBOlAMf1sM7RW8pEZkeL0IrW+ibcRJOHurdyOX65ACZ48X'
    b'nNOMJFg1GMa3FUSKiVEL2OSah1SVOqFBPXRIUZl1D3Hqkl/gziN4mkdgKHLC69ttl7dHO8YtMeDpSLkX6Ek32hpFs/O9WgzkmUWw'
    b'OlPGC+qR1ANnokomjsD3plsqOTQU+5ICjAhAgYMeMy17AD2W4SgQEMhCs86WYCfGYnKojhyPe1Ipp/JcuqSOsFBWTGugcE1Snh3Y'
    b'EYlXNEy9R84l2Uovlu8vCRD8fKzfq42CYeqS60iMJtfWMNNyKUvq4MIM18IevsLfRZcDV8DfUKqQZNrvDADD0mTd27VCBEsEDzxL'
    b'tOmBP8x2TP8bGHlnyAlP7vjGwRBnI2vbc0Ypu9TuOpHyXWACdErkdXBs9jQZBRtTopQIo/4/p51n4kSW55GKISB0vdPM5tvbxBun'
    b'XFfAx9r9ppJ+zwSCaw2CBVPjEfZWB1CBMWFFqLi0eaoBrdgvEItlu7GiZaDG2fSxpoJGUWuuRgLXgdrNaSFVW2EPMSxLjJDQ6eRg'
    b'TIUHBEMQgYmZEqpqe64SJxFkrxeDpzPXaCEAKnnRc/VPy0DUnmVVCmBqasO+PqSKI+uj+yGYoj3Z3V4F1OCrVN+ncP3nLS13yW74'
    b'rJOGzuHHHh07oFS3OGdBDYNJkAdBEalax0zv9rESKksL6e2clqBBicCW07zRVyQKid+wBws6WZjJVyRBkuZMA2TWIFAMEfVQsa+Z'
    b'qqF29OKpkTDYMsRu6EC+iUCsgRR1MXty3tUgqR7n8kk4H1WpdxdGTLnAZUFNc0vJoiMfkG5PfMvbzbh7nRiTUnWiIGptSJVKVzG3'
    b'ZFNBKaI7TLCDgCFp3O4bCEwl2hvHC6PBVq+j5dz/ogJH2vRR7ClOdG3w3Wkq2LgJg10URKygOAJnvEjs2vbUXOKdGVLXGiDQTJf3'
    b'3WhbwdPqgQp4y+zlhaAiPqCXrWhpr6hKLcjHGQ6tmi4CPe3WXfQMqTF1YY5JMkmtF6N2vHMc4PUOfpg569SSvgfIF6D2YU0Ccrj3'
    b'7/O4aCBbab+EnS/rIHJ6WjRsYE7HXtKg8h1oNRsL/F+4RiP2FkybM5yXP6So9FKQ4fA3Th3U/5Hlqzv5emKWutzO0vcxVdYW49wm'
    b'GtT4WGG8pdUEU7kO/FrCZy2XspLU2ftUUyKT0bQb823KaKNzLlHd4wP0BU9nMTTcdXrUR/BzZEqezQa67R2hyrqzT6cDZRu8zRp1'
    b'QLUwJ9/J9OYuvPefkcJtLEi6yzLqYML5RGCeFvuMYpOqdkSvub2Y8TK9kY05eptFCJFI1woAkrZyEzEZn+DAk7YBM5cMzsl8NMiQ'
    b'aNq3hGbLRJJOhnAp6kqHoVigkXQGZOCD0MNHltVGVv8hjWO5KDhasfV2P5gwSppIzrk0dgUz5QeJ+F8I39UWCHZgRtcGOlOg1OMm'
    b'C++JLmTkTelZnSQTYLoz7UPeeQzoYibEobKbZouSaYBGZUYUkseAbtkBJVp2KIRxQ82bEcD05Ck7DU6wB9oSNKN8YwFakpleHFJq'
    b'xvGVsxZC8oFdneLGHAWwpYMFRfkBAT20XmC3g4as84OvpKLdCe9FsPSgexeVEcpIaEJ+zOwOirLNUeqQNUD/XaSwow46TYxtJ4Xg'
    b'aVKgF5bo1iHACsrmnRbJFOfRXQln+Bn11hcE5O3dBI6oIdpiCXxlraKXjRTPIikAoDajy02qDifKmnddlZ8suk3KiJSY8fs80ZeT'
    b'r+3b8W/h3DihoO+C8j1xQKGwgtRTDsGQY3NgnCHdi2AbJRK6iokLmWwcR/Ro3vG1o0+HHeVw6UCVQe8ZnBfNUwoZpAM57hd7qWzt'
    b'CoRtadVYWiIPj8HCs/46YBx0m420iGHblL3l9LMIZJQU5pxFvqRINKP+gZiEutqKJl2X/vCIBkPFXBEK/AkaOWzP9w0cK68GAyCn'
    b't3ZHjXKHsdYLFNdUP9VOuBoNVqvq2S8v7PVS3D5JRxGpEbBNQ0UyB5oYJARSrOHag1a8o6Ctx43W/G5+WokqK9b/S0FObKJFvjLm'
    b'DG0aKFAvSLl0t4SLQQZfl8Nk02Dj2d0HgZMHcgSim/0kQhM7oXfMe4+bIQa41IhHHDSYzrzasuU2QtuKDtTwbYSybmE6ZNtXqQCF'
    b'Yr1uqPTWNwBiNNLsQKPHDQ6BMVxbIe+FlBVHSoDpIXtcGVQk6wmSGkjbkBfBnlxY9LVz40ipuVqVpQQZLY3uxRBLqbz8CL/Zm+C4'
    b'iQGi708NQKECMw7wjfKi4QBiZ6QRkzGh/DA9bcmIM1UHUxA7ZcJ6DM0jcUQ2QApPS4VUvheH3jVWYvLP0NDpfMEg3G0T9viC1O2w'
    b'GuDcmBu14n4LGASN5ZlcF/jv7VyHMqNbw6kfesoqtpc2k3YLjBQcIeNgeYnT2/nNWJ22W+jxghLsuVu2oCMBWF5SLqCWHi0KIAla'
    b'vqrIkBUaCJF4g/+ZsVuIlGyyrxY2EgvdRB5VA0EkQmTG+YDqbnAyMxmMzYGcMN4akZdx+lwUh2NzMKfCwqGFRm1HUxD6fWDsaOwX'
    b'cI870jLqwQImKAiBCwHfl6zMyMLYTiKwx95oQAaLn0rsDQYPnMCOxx/IyUj8f8cRA+gafyhvn2tvdDik04Yu1lSjulq4AOXm2LuA'
    b'hK1JNZFf1g0v0iXrOYZLdgCwOdAAuBIkivkPBobnC+n8zn6o1McUKnSsYMvDdzw+EHr3GlHpKHOghSIFenK2inkoHLOWu4fG3TAR'
    b'H9s9l0PC/kJaC4XeumsMsnsYD4kc0ZNhdTVKXcmwkmX0NZydGnBg38snX4NKY+r3AxtgmFHLER2cKxwv04VKUVFe3grVuphnB/ag'
    b'0qyfBu+jmd0lFngMBcyAr6rmz3HQJr9GTS71SybAhh5ohCmKpJkP+VYahOX2zslsbL/TYqLgE1uLQQK2bDsV+BALq64aIHjCW8m0'
    b'T3dPFPVGuHsnnx1ADENE021RE5upHU8m+gBoPTUE04KLjvriexxtZAOtgGEfPrSp6k+oSR9Z2IuIxKYTOwbiPyRE94pg8PqWT8wW'
    b'6FTKGQ3DypY5GJKtdyQUGonKvdloNdmFBShBtZpKM50XaCkr78qRDiFklY/wM9sOT+oUGpm0k00e3cUi8RCynaoMSz5/7jOr8Q1a'
    b'Jcvt+5RhTVw92gfl/2rGAjitJcWcuTUoLl/6UlArhoAQygAfgek9A8H6YXCTtn6GOeMIUek74WgWYxqxrHsBHWjx/OW7VE5dnGGN'
    b'v08pIVNWF2qgcfbyG29xHZvzTtcBZYVt8OghnkbUaqZrwCI/yJOh0hRrmvMSzFAuYdLT7atehUZHhNYty2wyI1UKQ7hrMMNsbzQv'
    b'2Pm8RCIslv1kwCu5e+GKVBL0IsfKUc7fjWGdQx2RlAbhQeCdfkggU4cSwfW+2Eu3ACfM+hH+pad+0vfhVSg4SfTQ2t1QL7tLllJy'
    b'iEl1EhyM1uS7QjAIG4OO93i5D5EZ8ecQRTMzghVANnIiMVJX84WI2rJ1XCHtAtHoUWFIIeiWFaoLLH94yDG/lGrfMWVbk+C/MPim'
    b'0cUl1gv/axpbYZhbH02K6k0y2r+wD85JRQb6itMNCAfwFd1+N0CGE8O8Q8YRgaCdS157cS68TBlf7DpSuYr2Kw6ZvhlAcfGx03UC'
    b'1VRnCaj6wBS19C/y18IDzYi6VXx1feTohXGsYOjzISVwpi/yGFsUqPqvuoNcjlS4kwAhQ21kkQPnB3LJZJglFFEMDXeqDjNxTJyR'
    b'AEnVRm0Xj692Qt5YYm/ieJcZpC+IR6jTO3FmQkW/SZzBBHPP4gLYOKXB8fgwEui3EEsCgYbNMyyEoD2aq9OZEfDhrr4dctO9QtrZ'
    b'ppChdvtVml4jqxJy4nqva8q1C3ukyLGG9K9WHg2011N4lZIC+dJw4GZVY2GUYv7vx/3ldAK5YTtESSz0LgelkjxHYGF+JKDohjjw'
    b'XHEgMKuvNbTZTIyI5sgJW3YYqcMk0MRnnOrK9cCTwkD1sctb60PGD8cIYkNd9359yqiVzoZtRnUUwQEq6bt+CFR9fVhjmMOuqSE7'
    b'IlNbhNzTXGs0Y50o3L8FPc/HVqu6bL5JZ2LLvf/bv6AsXYqnNTE7jWMDkh60vaKNVQXM8uCWH7dZ0yS8jZzbQ/EZds/pnyAYQoNB'
    b'K5vPcqhsp4t7SIjwbd6F4HQ6VjAwclKb2f5Iw/pYfSllwhd2Csi3HrY/nECoWM+olyFUFIbKwUCHFwEAqn+sXAVvtdVmIu6wM/vs'
    b'PUHHCBXyfWItv0cIm6cliGVhteabYYw/vyDvrArw1gsGehuFZrsbrU2hsckInJqGEBsii0fOnrrDGKPvcDpcok2QgU+b+JnpxZK7'
    b'UO1pEoTSj8rpnL0AdGsuHQEHGIwJKmo1J5Tf94sqBMECvk3PZAgt0xYQGCa77yxkRpLi7bQopJoYOK/3xepxJKqCMdC3VxXWkRZA'
    b'YuSbz6hZAEkn08gHZgHE+ABxiC+IY3fD33d+gGkuNl5UTwRKf8gICoCIK6gv1k17uXnLnxpWfjG2lmH/wNYerg+gxQqV8rS7UrgD'
    b'MiZ+ITMWqyoOjOpTt0OsZxQ3TqoCvogpo+FQGQaOgVKUl3jKtN9xOKqLbjSZR25kRK73broRaWuILQu3r1TifCxXMGljllpDShBr'
    b'G0w1akn5D3gQZ/nAe/x9AQoUyLTeUxsN+jCOkeekMYvpN42gqUOJI0vy3bcE1wEXlDI51wgKBpeQQwb6N62Zk4MEOLt6PXX1zIOk'
    b'0OEmSFttw41G1Iih+u89e0sWaClP66MciB48+tYxg2BWitTryFE4kEN6ZEm9whV+uGCKmjJUI8CHw7UKlyhm5adkUwbV03lvqDdJ'
    b'XBJzh2/XqmqoXBAVJXW/6YyvJkFyX6KobOILZoJJpAmdpPnaoXd4N/Y2cMkgeR+0yypwnTC9kHclPmg1zStR9kUBIUs7NNDIOla4'
    b'/kx8bBvKATfWIFBtBF0/EuwFEF8o6ZEN4BRCiK8hs0QZTxl50+MS4bb2ATGJKUiLoLqMxltjqCyOGloJpM1ApV79YvoR0kKQsJrS'
    b'2giFMMIODf/zEfhgcOmIe/F2mhLwNXOhMZeGCdHT2rJRW1JU3GxOIpBFazTW0TuzFpObQM4KsoSYvQ2hNIOUGfCwMZnEk6gUBx4g'
    b'LSkQqBbDZYtTm9E+Moo3Cdk0ikmRP6XaUZJiKCsSVAj5gIFWSetAWOLrrL8GVDo6AK4NnyKROr+z0/uwiDMfKUPk4gOOJlOnka6p'
    b'PDdTzjsIa5CKL8fYsfguVkAdp8+di4+Wy7xOgpXs+mFZIdkWsgNTtov9zgiJk3kQ1nYGZGsyZkJbJWopVt8t0iRdwYtp0vC91c9K'
    b'efdN8PH4WAeoDsGSlxW2cT/yea8Muu52MnhvIkBz9f7BMsJsdvbURDpDHpc9wanw9LFPqnFsMweYOI+G8UqXcjE0qOrsUdbnO+gk'
    b'VB06SXg+AFHuIeWI/hb9tJkC66h9vDO0pq0ZLqwYUpX7cVaF9rJsFGQ2Zi+MvQDk5qsUhGBrWWjrY7YqcXi7rrWO8YsG2Bori7MP'
    b'WZ3xLUU6vASi21uMnodEOTULepJO1MbdCY+W6oUQKwcRlrDjfbnEcDEVEcoGYWW3Ur7O1SX0XDj3sDYmDlIlDXgh7s6VRmbQQPAD'
    b'soMJ8z282RjYtiz/+aDDnRxEOoLU7n07FLRIclYvuZ4QxKDllYDLdzcZ8E4356MXS5ly50dq98qFLa36WH0iBfhSIR+8BKC0t5Yl'
    b'G+97Q1oXXhSBYqSSKBqJnz7BlmvzmXfuNDLr9Dmm0wZk61ho1Hmv4pAN0LoaI/Wpp8R7himaCgfTAcTNneMTDnqUeVpOT8ArcQin'
    b'OLu8L0DiR8luNgV15MiQ1meXLm0u2PcX0kJJHYqDxUZ4Alw9/olyXoKP6V32UU66VHRYFEjdJqgrahiOQhTnq/dqD19x7+JG0oOs'
    b'fZlHjHjvnbHoNtzWsXkknV3DHLxy/NUNF3hMZIFy8cHYtKZdNGfyXaDzQyJryqCxWn2oxLBjYoAEfzi4V6nUjzPTeY+BkQw1ekBQ'
    b'cOutjD0jLDZUMhq0o3CUxPTrY4behVo76JGUERY+gIoRa3BslSxNi3mmR2Z4AD/gPppQY3HrevVxyMszyOpe1E5byk4hCeLX1noX'
    b'7gLp+pLe1EBn362oHhSrRoN0K0u4wauD9048T3SXjO2ZAN96UmcajeO5UkUXbCJWX+UjogvWpKSPBeTwyBQUVRdSLG4zZs5TpHzH'
    b'W1eSa0HL+5gk7DBVCHyUkHj6oKDgT6vwEGevBfKPMerFy8uSU5VGEMGmJyakM5f72VKLWXYApoZ3NN/G4+CdvqE3+84JYNqj3XDD'
    b'ZSQMhPzslFMGboLu3MwFdUHPjJ1+uHwJgHee3NDvadgVHaflsaDeDbts61ZyQXHkgPaMJn9hEub5pNYT1qfwQXuesmitjdQ1P5ou'
    b'vgXk1TSVxu8LAgKzRLNZKnwrpe9yZvZE1gU3jfopj4GFDArocyMNRPSVOmG1cKUAqQeXc59sFOEC0lysAjuzzm5YLZ2jXtaCxNDq'
    b'6V6m6fkwQL+dzMg2y+VXa2aKF1AOZJiRKEE8/BDEDQlN4vaVHmzqJqM0Q9UZcpfABUgLVigBLvnq9po1MOQ7ytSR7tGbyMFQ5Qs5'
    b'VLZ7opOEHCcrTe1B5NaOqyc0efXtFWqAskIDTmvhEFbv2FZlHjhUkt0ZuS6hj6sOjWU5sA4+p6XDCdYlY7oZsjCsdM4ImlERw1HA'
    b'0cDWk8we5Sh1HbzWNCAcjBG9PYdv8xX8aieDT3PVKEO1ydAKZ6oRvUiEwl4K7ENfuo3ceOEvfMUtjVLGTbFL+bMOVwtTP0bOXGhv'
    b'ZF5Hl6hgtRNOZcRrOg/Rbul4VL9o4EylrhGO5IoTMz7hde4PcQlyHsj4SAwbClW3nRS1Il0AWZOCr/BzUJ3Mfgxw7Lc4RgquwWht'
    b'kmaMVPLVOeKPpC8ZtfwYPaWJCWlgc9pMWwcxUgyVztIjxXhLKasPqlnI7ON8wXWq9cn51jT03R+qitUP68EZ21JCX6bhrGQLkg9c'
    b'SUfoKMYsm/wfyV8NtZNmeIa/3JjR8wyujiimuF3Pkj6j7zx9v1JDdV5WOO8Zy5D+qx9Dzu8iCQqKL79lHfRUsJRUtovjCl2DwgXY'
    b'iz7ylCUxXD5jkZCU1O3ekw4UG2GHocDMqKiPdty0Sf0XRu4QiaP2YFz1Ev4S3OyJESqaneH9fNiCEg+NzvmUFWqqtLFEm3aGi/5J'
    b'l3iBN1vnw7mhXCkzKTdXzabeM9U7IolNL1Y0p3hhBOPsdTO6wWBXXhDRrUshxaAKim4DGv90uHJlZRNfeptR4eqmVp0liWF5+Zkt'
    b'qYocU3wPUXMuA0nP7UhvUfuLjh8KLrDlp7enoVQGJZQVJRVuqGYrtKDows9oTpMOEUydq6K6BO9uyJxhA4LQG7ZJtg50DL9lCfTQ'
    b'tPGtPz3UKY7eCrkTc1REnrPhd8CGn7AaA2JfEbD2jIyIp6kQqMHQ98U2ZRHZ030MsXn0MRPVApEKnGuLNO7PC8ssm+Yw+Kya1MoZ'
    b'rmP7BZw8jNyMjaUS5lgt4roEdPyQsJBASyxBJBSBFs8ofnHkoUnSYzwzZGPVbLyuPO7tfZIkw7Qd2XbQcd0r2f88rsiPtUibpval'
    b'R4wDSvGq6un+daxJwMDgK6yFwmQTh1wmT9FkmfgjnnNXuHCAjkd0ZYwvbZbmIiYDrsQ2ZzrRGFDKKivMFhsYGre+XHJAwqTYwGUy'
    b'kJObZBiKQVwZ1lCT/htbEHUjP37RSqeQGOmsiBjadC+oJijIhJiX6xEZNISDe5y2nJMgRUqWxRuCQTe9VOWE/AKaxr4W3+1pCG2M'
    b'OHuVClcX/6L13IETlFDQkxrvi0oY5UWkwwYNenlNiYm+xLZuiQuh47ic3ztFdWvwsz49lYu9eQkmPMMPPGcRpqnpgreLoHifdl6X'
    b'N473tOTT9PXlDkIlDGmWz8FpCRQ4oSe9NCQF3vZXZQDnzVnyR2rLJGimJG8mixBbXbvQTBbFKq1npMkiWH13rFBGV4RXNzkWYh6g'
    b'AUwQ+pfWsxP/Os4VtYbWM1rWU97Btt6avJXNQWsKEcjhcGKmAffFjX+0fi7SQbeZtA7r550D8B1XrB9svq9AvJGtNZoKsbWbXFaR'
    b'8UMzNaZtOMivbURbRTMM/TCYippicTp1lyqkcUytVa7PneW0xz0ilf8cnsDM3pI5H+1ygEW91xxe/LwgRS6AZjU95a8RINxYUf2r'
    b'1fKa8gqDwVK2j8ZYY3LPWu5kogGbWEetpqs8DCtcYFciyd8TeT+FIAMUwA14bTsqnPbMADz2UpeYuFE6KLpnhgeZYHj6BugLjCpm'
    b'tLE0kbfHQnRFggdPkoZsC/gRLSQk/9Iqj4wQVEbJ3gwJF7rE6XBBnHZAKRkhPViMAjIjBH5C6zbXMrARhJ1vTOiQcpZezJcMdF0e'
    b'KzFTr17QybYAi4Vhw2UI2stugKaWEId8trCk0QmHocXCRta42cFGpOSLgGzIlY2e4CsMS45BaIiJynsyNBYslk12QqERlX6dSxEa'
    b'xTsfJfV33jmJu+ddGQl5ICd1zBHVRuO0faoQCDVkrcnq5gsjKJBDOIyxsYHbmQT+vECKCqYX6FSu48kcL8XOLxq6bWdPEQ8Kum59'
    b'xwjuPW3akP3j3QhPkNzzpIEoO/YaHFRa0o1x7Ha/ccVSULTLXfEUS7/uxluypCJgMKJoZnJBJZvBFOrWdj1YeTt29cNNcd1I2yiQ'
    b'lJpuEJ1GYHWUvgVThrTdQpgFUzKpYUo1CqYACpDaLd8gnQs+wLJ1Msp3OG2XSIQjDQhxuGsWdgJORZFeMWhbb0zDZx4cbZYegslY'
    b'pnMmQjQty32SDg1W7bqHHDLkqGh3b2l3neVjt5pIHHEAxslzml41WjeOxOkUd32n/viUuXdanHTQrmlEC7/7BenhJnEuxMzDCQKn'
    b'YAPbu9hbPuwBU1jgTXeKP4HynK4EpPa0qHLWmwLkDLQV2e0PxLlDTd/Rq9Yjxo02It1GJKeX1IGC3uEdTbRrpF3l/T94z0PCDW76'
    b'AAKpui+GUDimH9RTpRZCBlDowN28Qg9SYXo5UCMaS850ROVJWNMH7vPZpnI8LhXYS/rOkynKiemwbL5n6nICl3N5Xskts13gh/2L'
    b'JmlRw9UQNkh1gOvvzjEmNwUnt7aXMK8IABwwo4shZTOgJaH58PvC/ccwCLN4eGA4gFFTdx1ZNEh//kTAnO8XkHv7ucYtv9fgOeD3'
    b'MUD5D5d8I9MVcL32DzZj+6AbGnejelwmYYj5G3SsUPjD3rwxkDqhyQzOr2GfFl98YRZH7n5z9vLzwv37N+gy/vzKXn9eQKxwNolo'
    b'O1iy/FzkM6/vriDL2jrYQo04pQ5nssW8diUMjhqf9ulWTvISAQrr/GJ/XmFNIh5062ih3/f3FRITCH0vjKRwJ/K4jDbcjoIjEbV5'
    b'AXtP+AP8vtcuf6+8baZ1Le5GN5Qu0St33ACAxYCZG0TL6jfp961YDhQiVHNO5yxgeQbsuVG/BtHTaqb3Z9PkEhWPyXTohpmKNm2R'
    b'dcVSv34T0VSm21PTOe3PK1uMG7oRdcVNvGJzNXeBGufvH63995Vd/l7GpO6+LgNe/+ePJBEi8oF5OiFm+Pk5B6XXJYjfeocfFn5C'
    b'DIohieO+52qeUAHQyXaPHv3t2AxjU5C8SqAatJL1jeAHMnQn+w1F26ES/OVung2ff+T4jOikS2TTvNOhGHxGc67/fi8tmJ/3wiry'
    b'971wx/19LzSuft9Ltlbf76XQ/fXKF7HcRyrkgqe4C4OQ1wttVGNc6JTGsfiqiNc+Q1h9IbKTQBMUj9B2Snzen1eYt28J7rhJDN//'
    b'5xUcrNv9emGXv1eRdsrPKwgi/1yFoNL0ZRwJPJpoyhCOsdKJaCmsv337AzunrpifQx7BbcSOf0mXyLyzh49snXTl0TDNr0/R215e'
    b'7qKg6CcgP4twY+IVYXy9I22clHpm5RfHyIL2+rms8EcEt5cC2UR7ScGONvJydpX20M9bm1HO9ysSEKQ1u158+ohIf703dwhXN6zE'
    b'ynffbzlu6pU68NrM5kOeXjKAq973U9/V+kR7/FCrHcvZG66qbkQtNT9Yc57EDCTLaJycFE//+Rm91J8L7PV7gVN//wD99K+fTU52'
    b'yVCxpwLq54X0LBvVkY20z2C4RJJgQivFpKTfeuiCIXhTGOj9Oy6k75oTXpAcheokAsSfF8QSKF9/AyCSLlHetrX/Xvbdh9+ryCXy'
    b'+wUp7f5c9m2Gr8t+umnunI6YykAX0im8YJ1eLKnVj9t3pzCP0mmLqgh4NGcCXTmhSg7SH7vIG06JbsgZfP96l1U4/aTYNJMpH+84'
    b'LfsfZj2JmfDNcxgVUEwu4h7J16zfuEftn6WB63YsLRvk+2OY6QO6sMVnV2yPnxdQDh/wEbdLtB7yDgy9b0hpyZULEWgDIw+gLGCd'
    b'GnobX2X3NXVlSu4DHypEOoqA655hIgADqshQuLzXwj9UaazpnKMM5zD7/i8vyB+IOqWma/ufF/DFQq7NLTQECy/QiE8P1fEXiIY4'
    b'LfWjooSzjbFPlad1tF+vq1BfpFDNftmIh1fKPhO4puniZ65NstBNh1m6A6i01huHL00mVMH8VoDY2zQZItFABGLim1C+sjVGyaEq'
    b'SHn+5xXmRRUf12j70t6EY8Ez9DYS2Ro4TXGzPrnZ93X2v1xZyncVHwQXYrIb8/NerA3oAGSx7g+JHBbivMgHJBFaKLjuTCTyNebo'
    b'wHZH+dJ5YWXZcSwSqs+HAHo2TT1qi6IZh7dm6aCOY8GxesBSJGYneJL7JZsR888r4CjJpOlYhnD17ws6fX/+SKfvzytK6YFpj+q2'
    b'4mwfHvQQEygO5K8rf47f6n70h1B9i7Gu0A4TLqEfXyaYD9D2b+dj5PvngBFz5AA0DIlyANuojRUXLb9I8L7HWxzjqOzj55W1/15Y'
    b'h+vPhS2B/74wR+nPZfRtP69kQ3k4QKBXVF2qq0FCWWJm8kpyBwgQEnGyDyVg0ISOntoaBq0u1eKQK/99gairNM/lyuWRQfh5H/dz'
    b'uHIkVNessnAAsydoJSBozPLzftYBmJnpIA+8+a60lstOV43vN9EB/PUmnMDAdcF4pEwMl6CHmhLksluQxmTyIP2Ywie2yq3JFfmb'
    b'9DP3vSEJq36u8XvURpoVa1SPqRPZhe1CERZT5YuLRGaIvKP99gruGiuKAeHCpSi4h9RQ6FnEfkI5eCCBe3w7kT6iJJHmWvBMkXH2'
    b'ilEyiqi1OLpfN/77g5HngG1/9y3Lxd8XWGwvbNTl9Dc1Br4+F3n+z7uaHs+7u5ArQjl/aLCPhfMf45Z3yzz/GWSLZfkJ9iI2EmbT'
    b'GjfkPwgnDIOeHYZgMGYcEt9NUGOsmQaA7+lAWk9AfNV08thwEv+oW99e9+TMinYi4CtRb8vpKyout87PyIuBf3cYGhlXQx5q9B75'
    b'9pJgsTPQBSyuqLm6zLoyMEYC6vPFsVHRBXmPsSQfCPotcJkYgmHxRUOiz5yBHRBSI5sAVDCv8g7ei7wcj/QQdtpXQEEJX1hI2LSw'
    b'UTyKrA56fu/+OZTVQafHmjKt64HswI8LLUKGJC+/qoGYepkh3OESnt3gBVGxqu3LxqavOKmJMvN6UKoYD0ySyN78pAbWCEvA7i6q'
    b't0Ml5/HmLEQ01LV9DSw5CHvzv5ggHSKuH0DxACaCZ1Q47LLetG58ESxgnhiyfDVdFwpvOfcE5tkknpfZAgosDIM+2QKQjxl6awIZ'
    b'VenADjOQNfg4eHgy3VoT1gY4u7jW4AJpS793tNy6mswwWY65FO5SExvNmQkGuFTazKHVMszLdWbCsWFAM0WPs6SJJQwcLYk27Bwy'
    b'fDcO48CV8K/beZo8kXz72vi0/r8vPOTrDaoDZY79pdNoqLX/UKfR/lnx/+8/s4s/5TO+EMUYGkxlgF3LsdPLZyTVm0syGfKWsWdx'
    b'UTPMrkyeiQRfPWKbyA9tJmjoU8vkioQ+msG/pWoCfSQEgFT8ABQKuByOlov9GcajjLSh6kccYpJGKl58CHBA2PaezuYYIbFcSk3c'
    b'EVLUNTheNsZpOA/dT2cMOiTLfSTsCAvEk3kYIAyE9QICchhGX+/YW6ICr2Z/ZFDp7mg3RVxi5kL+umsgPoYcQ0b1ab2S2Y3waTTf'
    b'GpKipTm6THEJmDap3PxkeyRyrkCvwKQSYMyvzgJkrACwWh+BIFw+cGDmIMUM1hWXBgPrmY4R9JnoXkRfivtdgvJqznfviLx2ODAk'
    b'wM0biEV3i1ElSyU8HYi1NiGQ2tWlxXF7+jxTbTktSIA6oNmu5yn2jpCrMJ/+SsQJNcTZYODRyRuBmXQPEtPvJ7YEnZHgd0s0oiFn'
    b'lulS0RqQAgSGETjSxpl4XcMbdOofz0hvUHk2exWrltMG5zIjwYeNdxWSUguBUfCMRdWwAC7OkFbWR2OJ94jB+jugSnOFUJ1bbx/B'
    b'GxrBZH2FOZzqkea20Jo5DaOylqoK2/4zi5Lu72yZvYh22DN7AfYiN9CYTsFVQC2zlZQ8FDZoh5weUWqLmBUCiJyePJyT4ZArVHMb'
    b'NDPcIi/3D40CBvPdO7jkb4GSSkz3+gSzf8HI2m5Su+jC2r9zpC7uW7Qoe6bIB9YSxQZjRugBquqiniJ6Q8kkX/1AhL0sRhyWIb49'
    b'eyAgoCGL1zcYK9L9rc0FJqRKWHZ0Xg89RGm+uD7BxAXDkKrSJxhy7trhU9DEGDOytvzFUUAyaocinOSW+9hJzV6oWm2fOndN6dHy'
    b'mb1+KIUgkF3xUWgjWNSOYLdKk+H/Mb6RXPnEhpnjK6Kddgb5XUS0zgh96629s/PyC5Q6kqvQUUra7uBMFgVFGtuNsChg9j/c0FjD'
    b'J8m2VY+ax7R3Idm4x7NJZ76jqvc4WjfOEH1G7GJYcI2lMYSr+P7UzDcZJ17D1GG6iSv7iwLbnb+Jysge3jpSsK8cySDdTxncbphy'
    b'rc5/j7t2s9vuwQfLAg5KkBOBMM+4RpVxYWRcnby0GelMh9+glXeMOtscx95xZV+ecSE8987aGr6snSkCPMtR8rTjju1RM+EqItK4'
    b'tjaLAbU2iGgr29wowIHQKiFzd8jBo4UiP5IhdMnayTzA2T2QrKyGJZkjKdZ8nj48ppaw7woPeDp1eoGkx2IGleBP3s1YUTc7inkc'
    b'NskuMvGWaESUtTLF5l22D2I5397Kev8ZPa0431oX+q6HOCTeBMsxEzrhEGBsptJjB9pQ8Tzduwto8JS20XervbtxEFkn3TqXNKm8'
    b'kyqf5al4Yc5zt/W+N0nKi/IIvZewjaa19BZyWy3zYiwHMCutuUn/vCKWYpcHWQ+9BDoTUGNOj+fS5feEEUTkwX/ei7v8e2Xu6u8r'
    b'qmd+3os09/e9JEBNlktXIkpb6qi5xAD/atqHp91Wh/4a/WYikTdh25pVDj2zd1MFg/OCBWmptQIfstqQHk8WLA2YZ3WpFgGtulqg'
    b'LbaPyYY1N+Fi/1Dngv1sadfdZSX4kWspyPwp7QzmzoI5Xk2AXUXqImRV42LqsZQtBuRNkiPM1zum0cl5KoiXogttDswqX1CbWNNb'
    b'7WSDBwTArtEONXOEsj/ZYBtwzZsjwN5zPMB2Wl07xJPeL9B03KEMhgcZFuYtn2pBwHNQdvpTRUgPtm6PbkVFsvnAFzsf5Lv0kloo'
    b'H6HcXgBnj3ju1O0AGjCc/gIE23GKoqSaGS3gRQX1VyMDkj0i7llNsb3K+hA+UHfWg2xUb18x+4bxh4CqTf74vIB6zG7gSPr35Sct'
    b'zt4r/T7TBpNSHI0Z5PXDIx4Ntykws8sFDVyfy0qUEvRIyjtVMOiRfX08sR3psSsqaRmSPUBPr3NF7wRdhl2Dw6DmFiKJEn5JrQr5'
    b'MX+I2hMXrBfK05wBQvFR1zCxnCgPwdjJHjtN+WL0VQXtDa147q/YgNNPcUtATvCOfe92OUmFW7B5M8y9NXcAo9ZqAmFw7FlYE4a2'
    b'InpUUmUPgNKC7oSZSygFdRVcp6RgAAvl9vvh0VY6jXjNjOiRLcql6zYk20uMQ3f+AwD2bO1AGENWyUyMudAmtXbP9SUBOmemqF+r'
    b'eKzg/9bTBpVNNy4h5EA/+JUZRWkFm3rnDWbhUNugWC9GpQCYdew68wlvzhN66v0zfkaUojslnnnjZWfeMz9+aUtqFiv74Z0oM9qH'
    b'AAhwReyFkUwWaLbVajMRWdjexcewhBGElC5kqBWtYwSayzCNMKoGhu7vPG3tcwojWYc/SwSWC/xgR2DhFAb71MNgxDyaOyOOPC4q'
    b'DqykhydkCEmNpHRgTWsKBwkdzpVLycQbTqo6A/l7C2mlSnqT+lwx/I5AE/DKhjAjn24qLoIW4827CRXSNd0AQCICU06TQZ9GDHy4'
    b'eKVZN7Uumd/yNTt038AtlMJ1PcJ/RFiiMTd8IoteCgOqsMAATLVacAmPINkxhV+4BK1o0laSyd1D14yO3rvPO9wxcEas94vpABGv'
    b'e0kkYiFaNhu5bQ88jT1z322L7knlPMe6LIoLooxB1SOfRKYcbm/7MPynrNhWsgZfhoorXMo+gQErNUWdALC8R3KcssWIGNMxDrfQ'
    b'AGBjUNPXLC3wu6HsKoEyRzdzgY1NOO778OJB7hwjF+UHu8fK3mrrFHel21bj3Xe674+JO/zUFvFOQHy8EK0roPCGPiPDhxZpDxJK'
    b'TJSi5Pj/2HvTZFebGzt3Qt+P7Jux3PD8p3HxLABJ8kgqW1VlqypsSaGIzbMb8s1MJJrVYHoLer893Dk6zbYhIp1Evp3Zij16JYho'
    b'sSMK7lW50woBDvqZDVYhHJVPD4TO23EJFnEIUTpDPOpbfrLGsAoV7/FK1a40k+OcyDF7+ieR0leAzTJXzrLtU6A9634qVzKpaDo5'
    b'7kyY3UaQ6u25SyDviGRU3p80Q8HAvOrVbnNAu2+Qg5EqqsGPmAr7EKHkWh5bmuKVoWXusCn6TA6dVXBXTNazghlYvKKCmFus4ptA'
    b'qZWJMdKlW4Pg7ClLt767lDujHiIvktk9xwLgVSC4n/kZApD1DA9P0FR/fgf1K+UrO+E5PZ8hy62W3RPML4hxJS9HzMYaDCYPcWJt'
    b'2lGAV9fTkAW1Vzps2T8R4R87wc/1qUnJftkXOgpAFJK///NOpaLKNOd4d0R6edg8yXUyLSAu5Rl+0w8j3uGx4Ts5AhfOtVdOS+wJ'
    b'uio3xN3koRcyrq7oy4hdrbZNIo87eVqYoKLjGvtqENtmQxB25wY6urI+Y4mJucNZgQrvhxvS93No8HL59pR5B69870gcWLO/lsbS'
    b'LomDME2oTTNEhBhQb1JoMJ1K4Kf6JFvYnSSf2q7A1Hy8jOtAjXHBJYiBaCfdsDu9kpm647SXroNBOM/v58L7jjgjaAMsvXm/BkpH'
    b'xjRpIIz/2w4UOaLIckO7412ddG33sxyxgnal9RLbjKSZpD2pCADvsTnKhEuk9jVrbhikYWqYvAEMJzUJDiR9FJRg4cwrwqExjvzE'
    b'SpM49lfHbK6lI9yk5XTelVw5fHPNZNFA+iNpHk+AF+ejJzp64No64lvXM4qegoX9LYr8hE4jA1ZStqDSYCVod1Jk2NJptNPe085W'
    b'DPNB3Htdkj9eQBOB8m2HHfOyR4oG1u37QRF+f0TJ8/cLZEk/v+P2398xpEgxF2K1X7kH4pYBe7O0FHuIsFQWMYaCOQgYf8nOYaSy'
    b'HFADfH1wKEhY3x8vIBSDclOpJ3gvdO2gQtPiyCbyz8/QNP55QW27n19y++8vGaIffb7lochbic91DsbXrnU8xHhGziHttCAd4nTl'
    b'QlEbG4MGcnC/ApzuT5hKCAr+eeFBrS0CJr+gu4SBjgbNW7sH1JrzX04DgINVPw1A7vD/jwkD5ihkD9nocdfecDyWOsDSZwlu68/X'
    b'vYjNCoTiEeCJNRNh24/vK2imsAXym21gAu0nTbsO52YGTdll/f0dQs99/w6W5/M7XjdrhBgQ6pgjp2PYlCNReV1LZnfpjm1txnjD'
    b'Dbp3IlWaXf/AXUMCdJzfr3lz39+/JYfR5L7+4BMic4Tcd9VWoMkBnvA1kFoZCXLFqN0l5KzSkRr/DIaPtKZJ7z4iPozHGdK8fvT7'
    b'+vUorI7xrN7+ZQKQ8d+Nxhv6FEGbV3lhVUTPLIqW83AF4i24Pkjk0LCmZQDx/5wA5wgQDcWq5gy50wXHfvFTXvw73ogAUv/4jVB0'
    b'/rwRR3x/3si4P2/k3fp2RC1Y+tGlH4KE9XQy2Hbx1OX3TnN2CMOdpZDT5NQ4sHGLgbmktb++o6tn//0dzHKGtOl7wvlpuNAXz030'
    b'/bUEs8hZe7n39fDz69/LwH5jsCsY/SXcEoE7yW+OuAssO6H3sEb7RFzblv4sgL7RSigeLMqUf1uS2S+KrtUhHipxuXHt+nzBo33e'
    b'hZX/TGZdjggBnSl0hLNVRV61bECY1BezLHX0HwWCpOfofD3KKUtkSoiRkytIZBLA9Rtn2W63H5YvzzmcO68IJnwkVy9u8suVLow4'
    b'dcz2LA2Ha1WexuX3C6t8v/DC4xgZS2gitCiECO+4DXofBeGqonHQc2/lZN+Ej010GrxmV6t5g84PCjeKj9VVwNZRJEfA7HxO8T+9'
    b'Wm+fSI/FG5VV43aM1z0YMUeYV1rnJx7PoNW4s6OGDgqu3fCndjyerxe+TtTGVnWHwyg7glTER5Go7myJnHm1B86tpg6hZnslQM1H'
    b'ykfH+ZNHBn3k46H9P7gXwm0RfRnkTMtONA8z2MFcze0uquAzqAoGsAKQM9LW0da0PIShlqWr3sQUh27Jld277SS7BO1QWWwLk46F'
    b'u7DnymKuMi4Iv9nGVYelcngtTdn8YWnt5gciihVw1vsmGpG376qAk4e0SCERgfp/h/yfOeTj/+ghP/85h3z89zrkiatnAMVbbO3v'
    b'mhdO9WyogPFDvu6OzhQUU43qwqhIIwA1mj7ibdv9ammpOcdDqjwTFrVPQJq0r7YUa3Tvt3N+f4Qr9+dHuk88KTC9Z+88c/I8K+NW'
    b'PAaEMhDYTk/pqjZP6MboQNvnsY0dhCW20VEpH13jKecFOpwu+q99hSc8hpU30PvYwtN69Qmilb/y5UF43ttvuBR1Wfv4wH5JjxK1'
    b'ULUkpDXBG2XK89lwVmv4pPagO2ZLsHKpUWsl/fCDgXhOC4c75/czjHSEpHDkQI1GoGjbJrul5G+OgORBc0Zb6veTDv1+x1WNgHu3'
    b'1/2N6QgEbPrvLR49+kpo/LfPBhQ8PazsHK8KkiXkDSA9LPH7b+hpHATrAWn1EVLva8hbnkH0/JqY2PvyMywoJ512PRiYNBL1jDoG'
    b'P57CsnV/TgglrJRFg5osTXk3INge6TEGOG5RsI9UxuQ5NmOHkqbjPe7uNjy5Lg+k4fMCnsueUJGqy+J53vj1S2KPIsVRemhyb9T2'
    b'gA75ZIYtyHwabs8JOw0GV2jJe0bM0aUFsnuoT/gs/NKy92QTrxGQO4gbhi8GYxhwWmFbwBa0QC3an6tV2hOBNlG6XwgvHqwXD9bf'
    b'g2dK1VUBQSyWvw0XT0yTi5i9WT1sKlp5ECV2dEFSMtRvvMPdy1R7y6rkgmKcvxBKskTwZ5QIMlq9ECXfIKwZNLabxD+UfNRK1QOz'
    b'2w/5glvDqr1KGRJQcNWUnVaRjBTW8voapjweGNMbwOO2r3/3jXlDDiUamyA+QnpCNL9VU9Jcdf1eYW9zACAMGlE+E1FxAghXGnra'
    b'VfRXMBeufkB5ImjdYvwWlx/X7kCFK60x9l9gkXHNjLqyasTDyKPdx+AApnNjSCLprq+vIRw1zVmCeubXzw3CPDolZ3oBZUcPdwsa'
    b'qy1D0kCexp+2PJ7QI74uH84CrqNZZUwNidOSfTnum6jgABTFfgeY6++qDsIhF250PQDmBFqcB31ac1w0gXChgKpPQ1eLxvjQltpQ'
    b'IC0sFmV9Gwq16FgxiQfaVdXAPBrpglYKu8QrDx/mspo0CCQDJ7KFOgi7BKxU2vgQ+PEw9mdahd9D6LQoCFXgOPZpoBisiDkHGx6E'
    b'8l7gLU1mdhlnJ67bKT54Yvh4xt/2EP/5jNJXvWMxLe1xvfCflHP+X5Ni/nsSxfL3EsX/aFH5IdwUdMfc5u3IZSYfXGP4Km+bECXB'
    b'mhip7y9cEXSMSI5GRUatydI5Y8bvd1hg/fkOCwqcGGg8fgHam/t+4fXGVghJ0ZQ5AR1kjgd8orgcuPMIQYDnNclUsIFRWhn0UTXF'
    b'eD4ztXGwYG+PxGunDxxMccvKqwGSbZXtMznenGQsIYZ+0o3/+Xs75W/e289fJvp+/2U1QH/evL23nzfPe/u8FX9rX+/1l0410k0c'
    b'8WMrL31kTRLHW4pKG79F+/vH5w+YpYLBrnnOoR4LGO4WY7jk4fOOer/CKZxtmpquCAumH8/YogSEj0/evfx3E0M7WMXh0y+KbNmb'
    b'OPC4yZUOzvtxsGMDuoDO/Yl5WdUFgqKLs80o7LENp1p1UMAUuGPAtPXKf0tgB11FD6TQ04B22X1dI1WTFEkJI8gm2MaBSHd8Plul'
    b'kYxywXwyYUfu0CGvKrtS9JHufXLqfGyygDueQtcAHlifkRNq2ITTndaxJIewGz48eknFnpBARn5rCbsUsj5H2Ff8zaLsuTKqWBBG'
    b'd9peWhorgTzFP5ajyTf2BEBYGNWiOOXERlrYhXG+xef2oelk4Xf/Pk3n38oD98sDd/33pIkjjCjHFLjGZa3FNoGS7gTyIQwW0IDw'
    b'+QMmZ5/bw5cssWC5jtxnXHbIAjEcbWk7dgvYOhe6Y+cNkGAo8t3cepaCQbTxg8BeWwicckuc2GvC3UAg189YOjGYgLqJs3bbwvGH'
    b'9NJPF9uPzPduwYmiVKB7xnl3nyw2IAyfjUxoang29LxQqXyGUVC1qb0yq7MMEBGS+2ESSl0drPh8Qe9Ci1o9KTwd5NfIstlBmhS0'
    b'NzcpvkZAXNOV4utL27GoUsCNCKrykYn3wIwshISQ35T9BnzGHVsSmwHyM8+vL7c41eDwlF33AiaGQO7ULINwYek7g3InxrQutRj5'
    b'V/coYeA/4m3bsoTBkneNMAJim2OYLHzDl888zXrlEVuEMEcaCfWLI6LvFd2lhHSddUbDWyoSWaI0ScQPJ/iUvwSYKA5fUSWlP+nh'
    b'De7sKArFXxsT4eB5Qq+axND2Ctju1Xb2OlFxrA43VMgrC3DucQll9mHVfGyFUjb7EMFl1X257QCPTOkGnrftSEh3dcd733aga65T'
    b'OrXt8INAorXFLkOmXjZxH4A+0zpGYBEJASNI1DexUCB60f2eeb8BZMdQYKU4BJgdwMQrPedR5EQ6L7EDUxwqvM4Sh2K5iUNVeuoP'
    b'CUyMz4d7NNlGszIOO3K/GXTHH05Vd3SQLlJSKiQgc6MhhG+fxinkTTRviyKBfHclKB6Re39NoZwPE2zXymDf4XO/kUfdue+QUbAk'
    b'e39B7+tOY9HG7nCuodSO6Q25WQbtpgEvIEDXdLCRsXXzagRqmDo6G1aifXa/2D3m/fMiWeAr+Yy4eiUvhLNs7jOKEeyHesa7CTPc'
    b'ckq/F5t4/GDNHMvCxgMFjCCfd+G3UBdURdWJ7xHdOpAqv/KplmWaGHq23Lb0dGxzu7ITu47xdAeS9fzy6ILsnSWrrQPNmktGsh4b'
    b'WxFiP61Y7I9newKZdvAvIlb1qfgzVm5h0MmmI+E6Cfu1PYfiBUTAhwFAIw0uzfoiDBTQm6mbRp6ATvv0DiGtAZRjOnLtIzYQnH81'
    b'5W5sB2p3KxTu0w7jfJfj2wEdbvCyzVUscUSiMvIwNCRb0uJJc/Uj7R9aPnIIPbhTxIWI6iBUptgeAz7j8SxN5IOJ6APmtxljuJCE'
    b'StMLomr3nZNaFh9fVxQQRsYcJF/6cUt0NgNCu3C9luOIj3SCCfZhxKFO7pQQ4Xy7gTU6MoyL3QDQEGhoaqkjw6YUJ28+2l01NEa7'
    b'HPywVglpMsivm1swRICALSGqgGNvKFrBsW/Yu59HgaZDsUrr5zywb7nNXbdjqbGik4tIJuUI4IKy8FDhUEy61C6jQRMFB8gTji7T'
    b'++KYzLm38Z6iJh4YH+NTYtgTczVThARaqv9wr9pmdSoguQxqAFHpURhcnz2T7y1AW75lPOFuNH1nkLQafsj7ZjfILxc4GKNHxj3c'
    b'4nKF4SgLD8+bz9K8gy/QGbdt5Dh0iTfNT0dHMTNn5meb2lPwi0o9Fi6BO+PEV67iG9dKk8WSkhMvQTSjwBM03K46T3vuEn5i8kCw'
    b'DApI5BthIHlUTtjQc94l8hc+zTrveBSGzpM39aipHjH+52uQTU1ufg4oZEtQlCCk0dJei9IFWmgoyaoss2uuhWTrpRLpgur7IhL5'
    b'ttyUb2whS/epxGbWdXIRCS6Hpz1V6v7aL0ysWLnqbqvsH9KGMhLi+KkCYw8xbtz2pvyh2gUAw3e6VbSKaPZXCouLiw2O1Vto2jsL'
    b'4/o7vceWQaLK/92DguUDjWwIEMonNylVw+ERYYF1V4unjQgLU0DuEg72hAUcVCf41RVhoasFFNNVogJYVgzJazZ+oegSoe9Lka3M'
    b'hrpUw+fjIDBHf9zKz511G35xWNb7oGESCDGVvO08DgnGS3a6YqyiNJlgcIL5KM1AZgkJxhNRGfEQZEMfzeTnhYNkJIg/PIjP2z+y'
    b'ee/e3NXtYUs3UO4/2TKZUrOPj2RB7C+YDsKP3ogyZ+ANHwq3KueGdPNWf0xg8vzQ5+54v9jtUz2ukZ2jj9W9QkdD0O6rHrhHdU4h'
    b'H0zX0zpqCXJ5+7rAVcTqe9SwscLvWL3guXsW+FzCeACHJD0hbjKCImvaEXFwsr/4JpcWmQfwcACPvnfZRQgFWmjDr+TdLgfPUCXG'
    b'Ob+yq+TinbjKiY1E17ZrjHAzyWWTcNWf3EpAojGVCEk39hL/viVIE3sJ2zu0fu/s2cmhFYpISX2bCSi0pTfY0WfegUA7d02kEdRY'
    b'INon9pL3xSJkyRDgvS8a/byiO0ry8GLM5QaSs8kMb0ImFXasBiK81QnEiKjBY8MEKftcdoMLMejicEQdShkIxm7pzRVBZWHnzeMQ'
    b'QBdgpra8822yIcAHOt31o+3CVNX7YwSqEl1YQrFl1eJYjRwKCPG8omRCWlpiL1EzkRCAdK++xywO293dHLLPJpuijkGzHbGl0MtB'
    b'VXnGBqLXDWawH7dTY9yLai+KNSf7QvDdUXypXiOqVofBOAmC4+UrlvHPN+6ccpCcojFlrc6BuRCdRuynLk1N8P5py0bYlaLR206A'
    b'pa0ECpsihaZb5XXvJaxCE9cmHGXvwi5JY7N1WtgmL3eFYhZVn8Dr4c3tWZ+Igmy8qdDyqsM+fOywXYrOEyNqstnXaSK2cpTcf4pN'
    b'Cq4c+VU3U5bmKfsGrtrOnAgVUygsK7YS+g8MIFeiYDjktrX8pMFApvTGyzBmj8iDM2Op7RXuVoXgKAAOPRtQgPlyqzW52nrMZ6td'
    b'Oca6+AcfDZyO199sNdCSq7rMGFUTKvljRbOwwO3l0tzRnm0uXCkzYGdXe4JEz5rsuIXjGU3KhaquT38lTclFRBvYeZQHcgUyJz3M'
    b'4rS5uMDpRDqlnt2FPXWXRtQrjs7CKiic9ip8t8OxXy5Fpu11UVYE9Jr1kt3CA/mzEg1+zUERWEROeic3mL9/MrOWhx/SBDMll+Yf'
    b'L0zd5Zci2lM95VlnyoXdbyTnMTU1TE5uwIFXSBiMCCL7/fWRvKQtP5abubPQzb/4cmTlDhqYYZS33C/dVLKKFSI+3DOMjTFyycKc'
    b'+AkRbOc+0kQTOug6X61Khw33f9Sq9H9efx8A00bsQgy+Ovrpbnuhw4Q/hVI3ekTk+d1dJGRqCFeAx5oR0E4bCaiLfXDZoG4RYDQO'
    b'KADmfT/3LN2hClHSB8NwavA9Hxtzi9e+BO92btyO1aU3oMu6FTJRsXHHgTZxwSKi4iY0scfcaeMsV1yocj3PKAinzE5EvS+lX5i3'
    b'k9/M2KaM6hE4DRgsmmuIbMP3XLlLkUghWgY5WnM15HVA6+a2nZBQOo7hsQex2IbgGhuZgclkkoVEc7Lt7MJDxzYbmVuWu1Y/Fwci'
    b'sis3+syoxM0nbPv9gmDmDAGHrvisArHFqYEfJyqS3BSZ+4xsMuliom9cY6/K9Kp450FpfZUlY3hCdfEsQO5cD+sCBR05cLFvXlrH'
    b'g7DEaq4PzODO2H9SrGd67H2kBtqR5nnury1hINdd0nTQKnBcM3M/LamAo6f2Un04kgxe73xh71wJcnuDvDm05HjLIsMeXk2TFPQl'
    b'+wxBIMC5B41aRCBrqhgN2QQo9OHpm+zYTk10VqgJ71Zt8PqRJnhFo7aubMhyQ8Eqq1v20rl/MEwdeExkx7KLRD7neWEPHxR7wVsp'
    b'hL2fF8jrcLMc9Gh/9pxU3l8z3SoEdMec1qY9h4Ib1UbPHhM0evgW7yr+fUHME8jANU2t0VWn1Lc7oj78SZXHGCLtr7EJJf+g+ZXN'
    b'BzTNjkaAJRtPEOzIcuv6IoLUHb49RSlyWFiKAkvL1RuuS229s05/zvDsgkGG0DPzp9f8TNaISNgjSUciAxK3gorQlfGIQ0AR7IAX'
    b'UYgPymT4KGeWz9YZRwKoDw3YGDVjeBP7x/a3PZQ6IjevUlqFcXNdtYj9M/TXRv+0GRkhtQ52JgtGC3N0BEdcpCJfdxmdfSnSoAdI'
    b'U+4+jl07skOP3fPz9VSeeRrpX0RCLhPEovE/GPO1J5GOnOE/64kcCfOYIdVJIodHMvP0D13z+wXNB3HCQzsp98rFCqP5bFkZGgL7'
    b'EDgTftjQZ4TTs7OtwHwDe3ZW8k1KfGYHSLsNfZqoH/kgdbofh2wK7BFWh5DID3o61Tc6V0y6Bzrxcc/ZB1jwcxNws+QL70aEuuYQ'
    b'NrJiLpU9OR8TmuBwK2UfEENXn7vs3FZ0+uDX7f5yfzQObS/X+fYZGMyxg3SlOCV15jrdt0nJWFMBH4MY7aoF+YdpdcmotCZdwkCO'
    b'qHl9sGwrmI5m89r+mAXjXZ/5YyMBPrSjMvm34hYK2nq33CRBOjVyAm0Rho8om823RWA+H9tJL9e3AwsmfbxL7fcFZnYMTWcYaHoV'
    b'Sc2KeH1SI4EXamOdG7uIIhZ7y5V9CXGVTpo3lOZoJo5SfU46BZTAdakDjejQ37VjUXOjgSSiLmnjT6ir5kwgLEK4kjYTALQeDvLq'
    b'F1lu1+sb9xJaXHhHG2ciI2Ol1LvPKCjYtl7VKvrYw+O4h4+nhukiAfouaRpMWPSGRRzbxi7EzYC9nMyNEAZYCCG114KwHAN1proz'
    b'OkFUe45+bCN7Ix063yxfHYh9GOD2N3jbYl7XnXfbGOj/ESUShIB/OUCIZ9PN2bCIdB/9F0Z06/ddbD9fYxfXoTJbpnzHk0BbfLqd'
    b'lxpw6FZTsgP1JXC1GHk+HMO2tbopbEDv4ucFWqkIga7AhMhGbNJRaJ5hChlEt5gnmykTJwH7oByzyfRVras3zWXIxG/5QIdq8b0D'
    b'Sg2VCj+kMPxRLvEJw6BS6KiBRUhC4wvAcjRFkd450bmA2EY3ICdilIdgSeZrbkH0t+DUMzGX4x2j2eChEIwuWj/n04iw+IzPznVg'
    b'35ZJAQl2c64ymwoIrAWd67IGuuAodqxEiMVX1wE6cAmxOiFhYd2CTZqxY2yPIcLQwz3Ts2t5ZY7z2upbxgOhUA60DjkEOBE5rbVv'
    b'wEBx1oxDFv0h4pQndG93Oketl9wSSDgs+M/JF/x9gZ5OYby392uGDoIzSi49ghDB0aJhoHCJQSTEt/XXbLC1sKiUZl4kHHB6ps/p'
    b'pzyQD9Ir/hNsmrmobIB5fIk6bZ+9WQZ/ZKYU3tVMXjE29hhov5xpah8xXeM6oWKLNgLFB7zPFTheMXLDZlvJEfJqo+7wFebPXoaV'
    b'WPFkOFrSIeo3o5Gw/NSRNzrrEoEB89pi44CDuggNl8y1CaaLlGvflyuhaXe+UiUEAFDQ88tIl5pa7zO0n7WV7sUgt/oMTf1Q2uak'
    b'R+WFI/pSj7UsijwQzxKdG8mGYb5Mi77n7rKcsWCd1F+zfTO4JZI/uxnMOBvap5n3jKluVPuIfP68oLzn4PJWXN96aAtaWVIyFipr'
    b'7uinax3yEkNahflH9tIpGhG2CzyA7ZjD2A+Efvsa0c0AKOHCDRPCIZQ8Zz6/38XijSK95a10RngdhKXn04WBF/9WI+yIu3/dX4gN'
    b'IwkIXFJWJs+SsF3DhYJ0fQ27M+wolxzFSDoSF54s7sm9SHi9akdq7DpO3bF7XtrbwyLLKtnwxKwc4tx9DXRgyfbu5mcUw+j0RC9T'
    b'txcSeJzF5xhLWiKJ8RHbBeO4jq1FO+/2AoOIUvyTQseMMopUdgvzN9R8Zs26nh/HaXVmcbQ0oS5+H8NlW1JI2zsrI4xIxgrdKscW'
    b'qR51jIWqcawfhleVanbTMWnBR2dsa48C2NTNCT6+kjQTvknG7AaMRH28CEOAPq3rL0H9gxCsTqrSq4I5Wg8tEYs7x70Bpbcyd4gW'
    b'imUCzThV76EY0tW4OnFXbGiLCHuHuI3w2ZOPN982wkQVtZUe1xMGnsubK4Fwg+zikva26ODZALRFEBrScqWX4EkybTfkRZxsUkXm'
    b'R2RmhlZJxcekfzSPFk6OrnA+qjyZkMzv/xkI9f+rOI+kKf/HOI/7fnEe0zERLgVK+P/3MZ3tLgQ2F+oF6BZxTSsNLWBVUeRUwiGH'
    b'ght/khVD69I/j5vvYsazgmZSUAVf/rQranYeF3GhtBM+qEzFE0Gvc3f1O/Q15q3glI9n19UbthstQiX1VahhdEIdEVLJJhfe1V7E'
    b'wBu5WI+vEOZpW85FM8Tghzsaa0yiewslGfKF4SP/iaevQP6jp8c0darVu7f+K0/1f4NDfP5jhzjEynEFZrb3T53pOX7PdFfzVIYo'
    b'vv3nz9fDrcXsogXpeP4jh779Fz70XU+J2UGyWMqfYWF+f8dXWBgYhE6XLB8ihByM5lwc6C98fao3ZQBqIq/qCkkMtwcDWh22TQeH'
    b'Gke/5rrz0gZ1I07Z5f6Hu+nXsS54RhiWWbi4mAOYLeFc5Z1t2H8z5PGberDTtW9EvKUdjdVpsmIOXQlHwHPSIZPdHnbHwm6QYO7/'
    b'p1Hwx1Hv3mfo2Bm35crUUoRCv3Y58hAuoUzZkn/e33+StPTzAjfG54V/6nSP8Tc3NvTp2aojHi9IKBHBy/0PnOW5/jeS0/633ub/'
    b'y9QyjVr/i1LL5vpXUMt8QZhoWihZsdGJQFg6hEgbCYbL8tFQ7DM3JaDRllvHLkLGYzNYt6utAOCCKoPucV1tnjbOpEG3nGZLc+w4'
    b'M0vOoujUa1sTH7FbRAT6RnzEqweB3hWc2wokPhCNVVOMZifbR3ZVlmv0BV3rc8iK3eLOTKjsPGyiEhBpaZNaFdxrzK8mJAsgfV5N'
    b'UePSZ79ZfleN32eMS6142puLIcaXTcLbdIRSf2Iwazoh+kYH3T42K+X7ijB3oYd7CxQlSagZPt+aUou/1F7qdTHDnPCbXNd0on94'
    b'vD1R/tWxnFyYcoJpb1ibdvhCS13U/wZ53PjvJ0Az/kUx938lro31r6PM/k8kbv4jihfgM1qY3YG5J8KVEPpbGxSy6/BK5pkOi4tD'
    b'hvxIQXT6PMUcRk4bTGjoQrQqsYEeXiyaOn1/y5VE326gB09mf0AyK8iqmYpVsPlSJoEIYwcDyoID2s/1oTQmGi6zu5hVYNltJchX'
    b'IuH9UCHuMYgNnwVQcjjdl3AlHAzyMa/xAGh/Hg+3voOw2fFN1EH0VuUEXAjmbqRUTcP7bru/dpP1w+ShjvsEWJgdD+cIQkqQS6UF'
    b'TI/fF0wJPvfV81vOEB3XiW/3Uw2yg42Ggz8R9sRUjzsYuPYQj516mt5BZmNvouhzwgoFCaDCPHYGR2j++Q3XzaIYr7++MzaLQIuT'
    b'u+gTGWZkX1I3IfcpW3nILMouMOcERepjC9Z0g6U9WW1gVdYBeD/dGvSA1w76h2iBt2IFFzoTF4+e0aWPkzoTOE+NcNvUxbWl7Nvy'
    b'meAcBxUjQsUVP5GoHUaF6IQian9DIwjz9H3xdVkBrLJrnt79op2SbVj633ZLxEM6cnVTf/OP++sJkQCoE4K2h/InTmE1vI002asj'
    b'XK81simg7x1gJccYGfsNZ8pUhI0aoz86/Dn9szWYsIKCQqmEwx4/eOS5ExNlu5gt8qDsTagGCBEzuJmWPNn+RPPpYQ8YJ81wQRZE'
    b'yj5IQcRoPY4wkgyEwJN6Qq2pnx7xl8YMiKUZiOLKM4X9uwLQZvfspe19b8Lcr2hOZF5vHtjgtDP98RhhOdDCRCvtvbThRYcNYSZH'
    b'gIIyXWFYihmz3R3IZI2gUx1+reVl056LKmS8LoCdYIHr6zuEf+50kRyqgEItoFJcmXXkyWn+eOGSRmK94pZytv5/vAA9YkkUegQr'
    b'Szh+xmPjJi7qAGvHD6N/MghGC+wpHFEPrLsd2rrgQZAqd6I55w2PVKYlJ3FSBerIdKI2syrQvPJtS9FDsdgZB7hny8VQYC1ElMHt'
    b'5c6CVi3YeIxvWnjFWkgOjRgmPIymJ+pcgaCSDTeEbML0bW8s2HHVEH7u3Rd2anEpcGNJdhjUcBw+d+u5xezEbrSbe0mdtWYp1QDY'
    b'XHMEwGh4ECJ83o+EOdZ2AtC9iCDXAhQdPW5OnxUAjuYS33n/8GEL9mX32YGwx+0M19hbXaaCE9OQFptLHkkaaO60w7afsANVms/C'
    b'h3w6bwGmvAKLLvpVEcjEvSYRciLB7eAJ0/gRzXF8xZpLZaGibUsnWm2YQ86/eUWnahLMQk8Ln5PfVxaHF6cn0uJyH+6KC/pKLPdD'
    b'qjg9wputx4BCdGekUHYYUIaPNJGEmUmVVkGa1qp0ihNEUdkDoFtAnWjX2f0LNcbVtGIfVrYcanQjJtciZjGTajMgw9X5guQrLWnC'
    b'SCYsNxF5mxCiJCDTJ4NADgu4YLRPjKv0suEFZoy7KHFBDmupmdYQ4rjT59cKcscx6Dv2XxtgPtGGT2G/jnsA1Oga+xHfL1SgQ6aa'
    b'1BUKGGrwD37l3vHhyCAovBAY87mXMcgiuvifETb++zumvP4wdoaq8jx9qclaCUHt4wNwoJzh9IAYCQegoWSws8VbsRnvfqS1d9Gu'
    b'Q0wk+zAyzubdHrcCE9sUmHRBrim3E0NIRhd1ftJZ+whec0A0AXLrAvjM/XB7Dk8ZGYefKmPMQAxDGZoHf6+4LpkKNviQ7p7AHY8G'
    b'C+3FwEBwf93pyoFVgnhysmK8uR8nHRveFfNPXahD9wCeNO9GBc6HXWWr70o9sFEpaXbqHbilFkP1BEPYx7Pzv1YI3QX7mOEKtVjL'
    b'PYcNJjPX6ysLWgPrH2whfJor+wk8dkG4xa4TqgGgZUBHybcPbvXQN/N2xdsHF5DQ4hPHh4shmV9cr4xvGeInaliAdx4i6l55n1KF'
    b'XogtnnIJQk0/BmVzR6LD3t8Swh5hJiz2IDKL4+yaVyzSApRJLnpJPKPjS+1x45vm37xyKc/xRjyuNUA8++MVeZIPrPSK49W0/yge'
    b'Nq7QX/VSD4+rCbW2BEkbJO6ugsw+5XmuuR4GpSoPrCwhUlXffuDnuVTbiBYSHGVACrrgdKdikQj+IfB9gNyXKx8FY70cNS7WAM5f'
    b'Y7PRL+Clkl0cngPuMxESCW57yUtwltZecJNFzKwlUYB7qeC7iaOAtr6xR+8OvWWf4dZil6JHZImYro550XwZHO6B1Ann3a18ZPSU'
    b'y33JNgxNyZS2kOZC7Qjejl/as7n/zkC6INQP7FmQ7loWUjOLo7QnWkVg6oI5IIznnJvu4qBIcF6XqRkiCQjdhs3qjciEQxZyTPfx'
    b'uUD1oxe97kcK8pzwLmhy4XAgoOpPGKR+kx5PT+0wrFT1GWvJcT5ydkCSoDucZ8OdBqwGfEp5+8D+whXBKPp4pFYgYOxhloe1arLI'
    b'g6z2iDFVfrm9zxXLbjUgn7OFhDRsQRDoJQx2VEvpEIAnSRFQ6Hzq490nAoo/nYWKmRkViE7SoJMJFRVeqUnPI5/qssV62rUXrLL9'
    b'mszCpEeF1sMOE4VJfi2FqxlZGQtjT4HEeJ9nSTVBSIULOJcTrTTVLxlm8DQZaFgGhgPDD7SMZglSu/guEPXLeUkT9nP2p4pv0SkT'
    b'CNznkN36dCd/X9kMP7zt4UoZcge1Q2+/3dVPp3v4fr+y1HUhG8Wp9dEHwcQgYfDkrQ5MqDteW+oysg59TpZQwcTze8vJF8V9iXK6'
    b'orBBwyOJMxIZH96rBoEPcZxEYAYvgsukqz8SYQhaC7nQOUkxPA2Ltb6jrDwAVC2aM2ubGXR+XyHogCqd6A+/rJ4CtqKcWx9bVU7A'
    b'YIszoxq8d9mEnww60GNI6VcGHeQ0VoA3SajsakW8t76ycZDIyQwnW9VNti8niNdK8BFXAircMxs6WJxsmD0Zcw7leL/hfXsEPwaI'
    b'm059nCBJup8QviCVx6PHVUQyG9qYBuHx51pPw82xDuZqK0tHu45QhKkBNmfH/fGKuluIL4wgPs/65yscmo6XKBddqqWhJQIZqJRv'
    b'P+Un92rJ3A18mlyrSMuO11jQfejVHm6B5NNrt3V/jhI6ApJ+9kuasKAuMIO9YHUwqR3Hy/W4YwOBW8TXpARrVcOH35c2jkAFSRJQ'
    b'+vfpswBso+6bmSJ16gYi0mlP4NmeQUtBEAUx/FY7IbTnJrKyjZzBYeK2i6hFCPph1dpQ6KKVhnXqeLvoykzwI3fMfPpAIKlpJKpc'
    b'ePt8ibsNA+kSkhtaZ2rG4Ehw07FtKYVikxEiMNtB3C+E9sC0Y3cpqbO82a6Mvil0Y9tJC2d4Cd0Fm11Ll1jefLTJGpZA60tPDN8A'
    b'hwdcXHf9EpR42wG5q/ek5LkptXbeL0pVW7ToFqhzqkUosi1uNex65UV+PpXabhtJxpOJszgvtPLOy5vhX1iBEMpzhBWONeZtb0tY'
    b'YKNScrqxM+AB9x93B/RGASUbLOmMIAcMwU15DCFRoYv1WHn+1aqg0GonM56KMCP8YjX5XrgfzGS/ADWxS67l5YVhGtjVT7rCdsfK'
    b'rjy6FJ5r0xUAlCNT8VPChV8nbQHJqqcai0yUaO36XUahpaq2eftBa8qNOMvDDFe+A5jqp9fdQ8K6iCBX/Poa6m9ZYoeUW8otkRBv'
    b'nw3uJb96ELHen0cEz47eXeGjp2q8DO+z6iP50QdpWUTqzYPOjhtT1vaxypKqU0f2M3aEkAXP/S2zlcOoIWw37tLJp/8EeNNTcK10'
    b'R27mlFcaoT2FKcauufS4yJLVez9EGSqMVBRBat4Wa0t3sEYmyd0gT0p7HMnpZXBYpfGWx5YrimFTDyaTyBxMIsARp9RBh1gF8DjW'
    b'fNMzGzheZoZ6hEBFWqM86CKPr65THoKKx0xMywtFZpgdnfWeacWQ1VtLboG0dvYBz9z313Crt5jDTczYV00/lCFFAR90sNYNF6N7'
    b'g+WGFUKDRxbrzFu5TXVgskyYUdBZzmXvuBbXEDHXqtuFV8KDUIvO7K0n805r3pHfxZrrQ+NGqoVRbeoPIOq0INXnioM/4iCt12OG'
    b'HMAlOOKsM9BuoarG8qOBQztm5erzaU76Hag8kYf3R8lJ0k/F4YRae+QQGT6O/UYqlLL3o+XUIWmlUyoLj8mwLdnKFiBOCBgGBBXK'
    b'gQIX/cwXryUdym5JztFgoND2D9oTGXMrJyJsd0HYXQEDfniR96g2khiwEymHFatKtK+urYT8Hkl9W3FDQ5K6GKaeKCvVasSV1Ttd'
    b'rUsOHEJYyLsBBqtomu2wUaCdfwQOv6+XVOCkuNDigODaJTihzzf3X3SYh3dDLJ4jQzpADLysHWqJl560Phc4hfb3kNk10AFiBUwP'
    b'+mokWY5fHWkmSi7KKTFaczV04kALLgTNzu7BbkhdevoFvakqvQ/OvUBDQ1/QAiDb1w0I53+7RbRt+b/0WFz+rdL4YlbuJWKlM3Aw'
    b'cVb+XrfILejl6svDBmdS8dH5hfWeaS3i2Bs1kvv45YNC8iUnDDra49ZhMTduS71fDL8hspwHC2JSGOwYetu0o+dHoIDr39kRfAYL'
    b'zPZIeyhnk3nYUZ5PGRghAxweU53OMtlyRkuPEZU4LmcsVUKo2isoEU58maFrCNcOmcdMbMQ1I59StcRnHtSwNTXt9gVcOL8gH3sH'
    b'5APuMQALH0M2yav22A2i61EZx25osJKHfz4GIDBQU1qJAGBfefQDDBBdn8GOPsM9FBkXdz+XbBSrnVyFtmItX0LTtEIioZqosVOg'
    b'CHU3Eqjy6+Id6s+yU2gTbNd4ZadgJ9BdcpSdQs/4hkk03AUrLq6LabJTNgR9d7hhp6xWoBs/4xgsqqOiF0Gclv55ytDUcugm1IQz'
    b'TFLjWLCluUQPz2eCX6O9fvaTqSzwwsoj0qG2m4SY8ZeDdIJUY1uDKUg4X0ojlaV/OwNZ2RNpmfTZBTpIB9ZLy8032eQSmnTOAmyE'
    b'9MjJPdOUEDx5nn8leEcMUAREsXO/zlk8TLBPzKL8Cc0wzOl+LU1tWZ8My5iWmUOJ+ISoOs8A7pB9HG3TigEo3U53kbadNlyEorIZ'
    b'1nLmNFEML0P9NaKY3QSt36eBiA4bBc/I8JPaXgAPOja9yO/mnkLGy95VS0V+u1dnWJJXsBW1zec+bh898l5pHtGOuesp9eekRlRN'
    b'gMwj4g4q4ZE/k5MB/tnPNbyFoibYEtutzrRDzvW6PSsuuqcFZRzXp5TzYbKY24iL2N7CFwiqznCCbRDwdwlTGCakMKhmBAWENe/N'
    b'5Jrulw98tvhUHv07jMO1qs/48bcn86zuraznr6mQMtV65DzqQ+vqYbGfp0+Jvlme5+LDOuqNmQMkC7Yr0g+QLc3ulBUobE44reux'
    b'2wf+dZDJXqk3OjCaWy4aO+VJOvTodbikO1PKji8hNyKB/8O9WTuwIK4AGd6aXWCVHj46lGgrzIdk6W5FdAnSGZXkbYE4YhLIaUv2'
    b'jye6frGrkcAIZV6d/csEWE/HudlIzjPDSO49Bth6G/hEe7Rm6CX4Rxstr3ZNTK8Dz6tmaTyt6X09SC6CfowI+OC7NtJtxQvCunUl'
    b'dpy0tV+s1vqLK82nWVWgGyE19syb3u5LEt/2DtuF9QqHNceGjHlnBG3EQRqB4uN9XRnVEq5elgom74RnMLQ+Zgt3P4oz5xVlxPvk'
    b'g6e3aIcjaxAPaExsAn8lKYbC/Ot+SQPn+djS7Lgh+UI+BD0+ELjIBNhtskUWxU4YUWmrN1puSGIuPXCSxa/8TkL/7R8K/XMOxI7+'
    b'e0r+0h9aXg4v6MG2RXf4kklEctrN5NhJW6nbwsFhqNhbUf6w0jA6W9LvF/224Wra5Oi2xBSh2+MvzTuEFBVvbCtyB1e/62wjurTM'
    b'1jYmJtMioXM7IzZMifu70VMdOhNHBIuIDozabw54q5AURVZFGQUs6tDNnas9WwgeO0D73CboZtixPyHhfCR2jrCkpwpc0Ixt7QDM'
    b'wC9MP2F19dSYEmi6Dw9birC2Dct2NimhtdGTaDvw5SouLviCFz+kRHyC5e4ozx6AT3pW+PXVQHlORMq25zmsBiT80JAGhNfDk4Aw'
    b'u1KPWLYSFsL8SaNre6Fx+2GpDKmstmle75KggV5F69dPO7+JO8eleEnTJE/iOEWONgOUmMaSiFmCjjZsykOjRtdnOCW0IpZF92Dk'
    b'KNVGT7A+OZZx7dC1vfZDrVq2jI7CC9ZHhtnFp06OVqOw6QEgcEQ6If2toQQ2aSU9BTtAdiEqO6awj1Ws45XJE05fE/3MD428+JLo'
    b'4tihoYjrBWZVrvUkLOh0d48hLUpAcb3lbAKN2RspMSKrSMnrmfMQ0Z8cJdJi2pcxndQTb1Jea1EmLSFUW0aMKucx6QS56lo9x+sE'
    b'bOpjWQ4tjHijOi120JAH8yK9qbWNZMKuT8ibFqXttPLReD501x+zgnGkYG/P207e2n6C1fUTf31lIUQVDRT7nMAVapBsn7q7HpHs'
    b'F0mS4Cs8xXY7+jU0l9UOOpxqLofnYM+MbN43Q7dPBSwwuRubcVGPNoKrnjIAc84UwhH0BXWYubwPQhc+TWoO5LVP6cdoUgnjJ8Af'
    b'+4rKIFhGzEftst2A1dz1xJL/jZWLq5F2NKmLZANCPOEv2VIzntDbZ480mj7evuFiaFyjy/uodoyRUDmh749QCwpm9gtadKaQlayW'
    b'cs6bo1PSeaQX/A7DRQDxJYLiTnzQqVIp2OszSgUVAg6vRm+KjuFA5WHUlNGh9QHz7dw3dSCF383LbylzwkwDE5e41IM+Ug2JXGl+'
    b'HcYpu9UvYUzLSPHt+WTNmx5QGtT/+YJu+kLzzrGYMrbi8WOhlKJtvy8onwOMwMKWbEcjb76AlWQCzVRa9n452LpIvvRkzlgWCD4J'
    b'gHQCOvCPs+Dc7/7IvDWaPj4dYfDVmXySBfWce9kfxvnBazMF9J8XBIJuIE1nojsAPyBO1R7m7CUF/xAT3/4tTDw/pxYBMYbc3FsE'
    b'FW0HyvketJCFHu6qsVP7LvJviRQGaSh2w05XLftlLWBgElhBmKttn/JjGgAavEfrTj1TppM7adbqkU6k763e3dkXByd90LyrOdK3'
    b'u9uSj/YF2wAPwmUaDW733aOf5cgb7bvm5I5I5JihNoZsZZcMhkh5gZfaL70EnIXsaU+fFPE1GprsT3+yaYS6Qv/XtpVsVO3seD2t'
    b'nNJu81NriGYcjXTAOG0/s2wS+zAVKe2bGEakIAk8zmKfGH41qViO/uXC5BHIjihNgDEDqAM1RYuoJMtuAWy5XbdkQGFCKcTnaoBj'
    b'cSG7LiosIQ0cOnrqzXN67cOlzLN9rnn8riN7+/7NrDDHBxOlIMITIfCoBCDzsGMWa1eTP2ZKotCz7ba1etqCY7hoCU/oFpLWUMte'
    b'QLzeunTpXmYzgUtFcLoDtQCa+QHqqJnUX3UBzWFA4olqAp0hFGvHU4UTIWWGAYE6N7TSa8xbFDSmyL7wjjJoTHnAOCqemAD6ooN6'
    b'iRbd+X3kGpAqDygrV5siETtbBzwP+hNkxYmzoIDDQ3Y4DkSDcZDzthRz5Fwc2JimuXrBQhPwuFmeXGkTqIz/PZcTnZoxz6fUp0+h'
    b'LXVpnV2/lIbgIhM7mBnIQ1SgWjr9WYFHqqjJDCrwtA4B1AVbE+P56jFVCC8qNKremZ5eE6H1cz9azvSLdvlsEHLH0OyU/K1sCWj8'
    b'zTC7WGLIWGx6uItlscmibsis3ClqwYSzked/kTOgG9vi/IM+7tLwfW4FWPS1FVe7AgACsEz3kklCsuQf9yMOapksio6xPzapsz1P'
    b'1+XDRPSiVlEcxyp8H85Zt8fXnGvyfwLTZ2idzBJk8sE7R64xNFp3pgtHvSwQxUlakgxa0EbA320ELZ2JpuP79d3CwVye2Lp1p/0Q'
    b'SH5BdXKSCS6Ce3cmzHNW4e6CE3RpoR9pysxg+FhIYDJdQ0e20VGkVvJ1kIySFdjcue/g4t/W2pMJRRyMS6Y+Kh9XISZqNdsCCACj'
    b'vRTrRqWwyq23PIKwFd/XLZEsQ+E9WPbzagemsXQ79srcAJDdEKUvV7ELqLpXfxCXiXcd/b90MxMAeK0RViCMrSWq+2kKnVAmGBpl'
    b'hvS0BAawJCshGQCflrz8RN/zMOT17hy3LEi9PXbgEIa6xx5bWNTvn9WikoEBMeoJZeJCo2l75jNysNBKypIuQkBQK1laJoNNbKaT'
    b'ulVM8/DjYaDgCCnpgUsv2z8Uw7GOl7b95udl1jGDgk6Qg8jGmrCbEwSJgYSVQdOdEP04NcxN2t7JLoBOS8B9WZu8m1UppdQYaG6E'
    b'3sHefQbBxRtygh+jkVyCgmTXN3nN9Gdf0bWeoQOpxPhSPYzEvEKPmEFXgiw9ijeEBQnRMN7PU50/v4qlwORbNsrh8CTwJNp3J8Tl'
    b'hQygn9y2j6G0GJ1MsAdsVYCQAZfpjAcIsdqPLbLCw9OWh4TJW01uc94gSgVmUAhHZH6ZFj7LZ1QI23mdb8ydkTL1MyUvWeyOoqph'
    b'qejLgU6viRRj0noAV7fPCMyueluvlrN/UM1cc+4q7xgdnbTjqAzxOez8I5HpY/0hZ5cLaTWgZOK9ykbNCyjUfMEP9BjkCQ09oFlB'
    b'Z/s1R6eh+sAhQ8LOHkiBe1Jcn8A2Q4qAOODrLG1w6HJ+wVUMQG2lVyi/w4QtgVkR8KfIrhxi2ltotB0ogp+zG5gHXCtDKhAs0KUd'
    b'LyxzXGtcBJWux3xSpmglWuoY0rpXsnqM0LeTLFlLe6IU8e444pmPVACBraUa3PLa7roYPp0AxHgpZV5TBsI/qLbgmVHJ2J9aBO8s'
    b'7XF0XSKnPLQgkYd3lI5M5OoQVkd5cGToI4A4T7TWYSdd/Gl9REHWCX6Ydnjyzhp7ZIHjSkz8AW3ETHnEkuNhicdHOZ8qh56zD0Kh'
    b'vIbPAtf6nej0+QSaBEZzDGeJ2PpCzrSvHASuJLgXECshHEnTmIJvRdYrnxUkCs+ra2BpI5jYEgvyxyusLTqal0xmZE5L53hgO7ke'
    b'ehRWagnkqlZbwN11z2N+VujC0s1+g5GC+QgM0Sf+d1CnSg1q2qR4EOBcc16tU0ZltwUqZ+MCYp9o9WCDyWodT5AB/ShWG2R+6RhF'
    b'5okX3wKdzbwmL4JFcsCKtdUbsf0aVCye/tR5avdT2fQRx1Tcuu2AMTn+iNZbo1VCDwb39RFXI1hVFj0WCu+YG/+qhdpDHjf7MacA'
    b'GhT7E7slfw+4hxAmz2DRtgIaDgHamTgkYMvt8rusm2xy5vAZti4+1H1sf5VcI+TCoDbt14iDQcAOqM8qy44sufgMRC9Nm+4GL1md'
    b'MGqD6dpyRGX1NV1imj2JmqTy6OOVIkhq225Hzf3Ddw9wADuc9Q4tgSPaN6BdVf5WrHLoUrx5nw0ZWg8Bu+ZCuXVdVfDguAkDsWSl'
    b'f8VFpuuRVd/G1vCRIusfL7CUdP7J0P2AyN6vlT7PTT4kWH4KOERsUye1qonew60C/M1mWDrLZ6czo7XiOHyjSeqBMgC28NJRAwG7'
    b'Szh390nfipXT5vPMhYOHNCK9i09SHo8SM8mRiCz2Q0e90lVAVWFvgO3zxNPBkIPi0C809fAGyWZQl8R+sCLCVmJ/fEBxTaCtPMLN'
    b'ZtljoZ1d0+ehchbZVjU2XbOfENchFa0XbIkdcH65f9D+Qv17RB5NvLncz89i6yKPMsoz2KJVg/L8a4gcEEMAYR/YocFOpoOZJTOE'
    b'kTGcczbcW4zBCK3GlxjPHlwT9Hmri18PFhxFipZDZSDd1PQ7Bxzg0r04073bKQrO7I+pZu+cANUCb9v/eEEMPKD3JYA7CrpVdgel'
    b'hz2ZFSBai3afBAEqMPhsPE9ee5CLI/7speiV7tRpkVuq4kHPmgV1HWqpFrbgzW8rIP4OP9X53oBUaqTHR+ryB6ptb6+2tBROZuuR'
    b'+c4lj8QbcCBPfGdJwDNdhR5SWKAdZS9SA3NhJwnOZVoP0sFiz0dzjxsPkYLIedQeXl4HCwjL6BxprfacCQc92/Lh4Ve5bst4/rko'
    b'w/9zMp4nv4tpXosMqGFjbxGh97dcmAkyTvAhCmFCO+JG8u+o2YMdOOLEsX647uJxNZ5aAsx+vFjXOxqIAu0kXHAndXxCXDzaTwIA'
    b'yRHCrg7EgBR49/OiRWa5rh7M0qM8Ee/JdvvHKx4Le0/e/CggBoCp7cP82d+VJtkzL+4LT0zPqt0iifYw4Kw/BhKcRx2iieOe/bIa'
    b'hHhhKscOnMpSwrVb4oaks4BFYPMzoAaLKFD9Jm8UgRG2RwZ44OXkdF4vOJUPfN9c7akuyPnlMhp7TjQ/r6D1bQ9rSJI781sGUhjB'
    b'LOfKXznYIvlQvcOujIdcDarr0+oX3ajRHcvQxpSKOPSBh1BUcSOVl/FAbrLdNFaahODIM3eY2Q+sPi/uIw43YAzx/e8CiR0aRiWM'
    b'3TRkqMLVBeJAZGLE6kcIsR+37KUdON8MoXKzUlM4cUFuuJ8/hLsVG7HSM1QO9ftGBjD69++Pkm4lVtBdhsQQavhVo9jO7k+1ywmT'
    b'xjutGz6hxA29iSpU9MGW8VU2TDqYZ6xwIC7ekKJfMLOMgW/BELJmOxd1a4aOL4OqS5R2FHZezBVbJVmfxNyCsOEq4aimqTcknzAU'
    b'1KFlZlIjCZF7DLkgXd5EA8hMjebxyUaRdLKnS0+HCDa2PTXGAjx7MCqLofobYDITwNPjNYExmxFB/F1p+K0wcXg2GYJDJRGhoNVa'
    b'vR8MPPtAt3T1GVsD6kS89CKphcSD+8GJ6uNyQK7bAShZwLhmaP6RR83u2kkzc2a6wLhJ9PT6yJOd9vm6r/6g9sDupvekG2jCAGeo'
    b'fWpLMqlJ9R2rsCX8QLz9uK1YsF8vt3WfDOC7gZVs6gxRrTOXeNFUFjc1EeZw8Ipc4APZy1my57uEKs94CpNYV286QA9m23Bb3+S4'
    b'0W2F0TtDDAlEKmXAap+ysEQbzjIL1N0T6oioF17ALeYbNAlIFE864VTmh+s4PknG6va8DhlRpMHDCcUr0S0/v0AjsAKnsCyXRojG'
    b'ADL4zUcmSuR+X5GYeSOunI85LwwKDGTLs+im+wEabp4HTWdUL7B0eqqi4zESndjUVNbdE7a6zdWRh9TBPMbxPTLGCRMIdcBxwsBl'
    b'69WF9hilBLazC0B3kasu+EiCJhbwI70H+B//LlrgoqU++Q+6AhC6zqcQrKG/hmWY8NW+VJ3LNm50GqYdu0iHojdJIZ5Zw/ZLQy1G'
    b'ED5i2KIqYKniWBGWDZH/MG1XC/Xrt2nVEMHBMeU+js+kt2kHZT9h/99XxK0ny4Xu0T+rBno5+3J0DqwKJ/K/PBLP2Y1OT54m8mua'
    b'+PfJ9mP1UlJURDIYV8JONds0g3/GNDISlZ+vSd3o/nLMH0uBxTson+RSyPcG2IFL9PAzmh20Dz23BT2XywVkkCu2sF+2ZWcj3Ihh'
    b'qEuu1jvvDJIwp7ohfYXWYWmejdN4UYenOfBdA2W7BIb3Oav3uspFh/Il+Cgn2a45K5ENvy9oGoWRHfOj7LMwKoI+vJ+Xy5Quy/V7'
    b'wgvLiR7wCgcdCsuJcN+NVofwphBpUWtbn8KSw1Hag/QNOWvQnWmvOsJzJ1iE3jFBJgcMdvuawhUPUAv9obrc52Woe0ra5rMTueNu'
    b'cLbjJOSLNi8GsYEVsbuakHSzU0V/d3FVuZOkzwIo1sIcUMiQ7xcIPmp5X2gSeU+QjdrT8Dip2drgMK0ewBCMb/ie6H/qrrYfR/LF'
    b'JzJeqF/MkrymcvwuzpPt1DTklRgP2Jn6DOWrnDDOA+liYsqWqI9iiFTzrm2+4QBi3Jjm9WfpXSR6As/1q5TP3BmX1Aakxq9qRJmg'
    b'jR2HQzTwWU78VdrM1H3cnK51dSkzR6bawgTcAcl62BPl0eUoXYr4TW5PEyYv5Sm1ndmT/LWQPr1BNyqMcAE7jhfjFz3uUu8r+Tl5'
    b'oabhiTHzCxgU6aMNVRkrDcfFNOAKU4JdOx0+0Ca5pCv3M5RZ6rO8mp8U0d7HG8l0UJu7va4TdzT+Ul+czOiUSJphlhDDZN/YnRuY'
    b'typBQYaHKSiCPln1obM0uTps2Zbjle/vVnRAz4OO9ahPRMKiKZ2ITEV/XyBIz0YjarT5YewPZFNqCCURpcWJb07JE2+axKXe5M4K'
    b'fXaz7kPCG8LEXC2Nfjf0cNDaealWKpEpSErab0lm6joVTI90zIGQQU+YAVItG9D5I9ljOQAHcZyvWv/4fTmoKnt17zfX2WPar2za'
    b'HvQQo8P9VbxvOpnTBXCHfiaKZfmgv7/bG1gMrfpK4AcZqDvSuO+7Zl1z0mTvX/zIJTKPT/8INUTdASQ5QWhHLbjl5tXKUbXx2K/Z'
    b'awX4hUlq1P/qNTYpEN7XnCkIl+7INATvW/QH7sninq6WJRPrZOyhcCDt6+fjOglfpoS+Aim/MDI95/xQVACf0I3NbQ/I68IZ/kO+'
    b'FApWgCqYQ9QSgw4rf+3oTUzmxkMCAjLeLcE4k2FP25lwdhqJR/6buRS9iYITQs+6Eg8XgDx78078fWVLF0umesf5H5I3pBkF3e1l'
    b'/+A4oF/sltk/ZkAM/HL6wGhp8xRQ08jDgTFd99JOzxZDU5Q9XlMRRH5X2yfhfAta7qIcma+Qtv8ebKyzkLa9LOm18rJ/Ft5+eXGs'
    b'WABHJRjpDrkDxO0mwI7xBY1DuCD0tbBro36MsRC6ot1Stp3LAT9cTVN//CrhQKOMmV6YGx/kGkoQooHYQ6Q5/pWh0EgaJQi8SlF+'
    b'XpFRHlM9TKw+GQlOl0AYsg9Cx9Eqonsfxg3HP1HYP+kj7VoLPf2lj5Stlsz2dR7iF/8IDZ6SQSkkGhEp+xoIEEwGsCWburjMo3pd'
    b'Xl/DFh0SX5jcA4NSnZhaeW5PD1dTw7SHfKR6bNIc/FRjMesBRg2OOtzs6V+DpJte3VX539JhC7Fchh0S2F3+2XBfhmqLqnWAlGBc'
    b'EAMj1wR2VH0bkjst6XsOh+GQS9hi1j0DNTd//5yj2wrAw/DXdfwitR99sPO68D+vyEATeyzYAOU5B1quVGSolvf4FMl1to/7ZENU'
    b'oO6ZxGJC/WXbZFFNv59Lwtnk3tACHI4jZZ4ruckDi+yvlwGLG7WJ8wBtREck/9YXB4Z0/iYulm0NRmJGf1SQpYk2325P9vOPFyQu'
    b'YqXActlSCehuejycjY83+420gChzr1Oxx19qxo6YS7DwiNlfoJnRqQZp0kMksq+/mPEBq1eHlOIFDcsWvUzaaqOFYPKBdK4EL4e5'
    b'UHlWmAVp1b//loo/+zOIhY7Pqi8ZbsRH06rjR0zfqCSO1XYaGlvt0/O6dAaRH3vzLbofVkO4F6JSD5we91mvhsdNruL8niU8oy6Q'
    b'oivHhrZ2okJ+ipAOFnRbibBTacx+66WpXNNglMHu8KAl6z4QXOecPOwdRTEGQ/uNFbVu2z2yBXu+IuW4wJSUofKZv/Jwh3oTUkeA'
    b'LIM7gaoShC7nw6mpwsB4+6jEmyrMoNbIBUNwn6Iyp7ikooWB0rvxwMPYD4XhK7aMPy+AqT9Ssg0dVTILAa4l75GnEn9CvLdPf0Ug'
    b'8J4dAUkxGLI5UsGPccwkCc/aBBXaatLaLB++ukULcqHzOaf0Mpo9Lh+9agBpNyTY6hg3CETccX9/vDT4SXaTWoDNMoYwipFD/0Jv'
    b'2m/2utG2MAFnrrS+uTjKPCtMhrm06k8+ctAQ4JDeI0cl3nUr/ZEj5S4Xv3zkFhHQcik5fvx9gVwFx3mq+/oe+RXU/5T5aTiiPzzH'
    b'q7uvpUJjhR+xchAKc7zHM+GwRUSp5D57O9CKSF+VFxivIvBKbVFpfaDGcn2mzwMXhoYK5WUXqLJbvlNzsqakkqxp5nWGwK4t9V7f'
    b'ZeMuMXIpJIveKLfMBOjhTRdzEEyMC11qm5DEJA62XxbtY1O1rITLwi1702J2pdU1c5eH30PxgsbZijLy9wWCzWD0W3bL5M6uG7QE'
    b'HzyMHUqxWLLEQdWPHZCFpF0RF25kBh56s0AxvIlE4OGigTgz3+wYvbmR+q2Y6oL+8w5lcLg0GnGvwUBXW7HLcXkqmvCCr8cClThU'
    b'FQgMfFWSnry56HNx/X2eODWrJXABhAUmA0EvqXDb0tbmg0c5BtuNd4K5WufPdyuNO/wHrFXGfMAa4pbe5xD8/YKe+dYkKFQpVUli'
    b'3HSPg2H0mIEsoY32OAiLMiSUtJpmzwiE1+cHgMEwPYGeU+JFjWRbuacsD9O9DdTyJWuoTtmnqI/oAh+NFR/z1ZLijfe16pOjcPTJ'
    b'Xp9a0pJmF1yZYhaPcJbhaFE39MQcD8D73uV0ty4CjTPdqS0ZMoeclSRYOo2ih5H8/mkniUgdLFxJvdc6mW3Rc4j9boUJ4PePvpJU'
    b'SIgvJQsc6ATAjkusBlmNBl3XL5IQb+naYJ7nsO0tltvifGxUqds70sXRYtHlj8O1o9c8D7MLvAvkneEG+GYB03tTK2QCRUxPLxcL'
    b'sU+4+3j6scCQjqSscrYBDQ3d2xd/5mUGwBD2Sw2H4XiNy0VqKBT5Jdrial7ViDqQMBkDZjfFlqg4CFZCArihjjwQnx/UcYDyAgI7'
    b'a3mh/YeXEDz/n685C20KgH3zcj3IC60oigjrtwEje89ZKv7XreIlWeTD3JPNViRD6TFklnNocubklkar5V8tuM2qV0Anr7gTpHaP'
    b'QkRKGKJqARw8fNvZ/vBXSVL+x//41xqf/te31pn/OdY6/x6DnPa/0dtM+dO67oRDdKQxFQ+uoYJMTjRcOoe5qhWWtyRhsRNh5bj5'
    b'wNIMU055ch6/32Eh4ec7hoRdWCxLO2aaIH9e+Cfc0eSe8F/UHW2Mf52LUFXV6OdYBjtJ/wB8Z6HuOuLkqIBaqYUGd2tz1YSCASod'
    b'sC+g7PpHwICsItTh9DqeHUpNri3AB7YMB4eQlg6fFRmo7G8PQa61R6ec2Blu+RyyFGkKdDTGT6h2MPrG8N6lVOAGIF0DKPEmqx/9'
    b'DcGZk9cvD/vjYDbJeKwGmczvuIrpGJiyclwKRPSqyYwSEfT99CXxjNMANhJ1hKctp3CEvCI4DdQc+NJVuorX3jRmZTtjJItl3r4C'
    b'hTSngJEz0TckmHtFX13di9FllDlzX178AO5uT2GyyVylrKeUQ3YBc+oLuwH1ZbSv3MeS0AnO7Q2EjqW7VM0pndPow4tcrxck09bn'
    b'8MIF6QAKfQYHPi8VEpFBEbdk0oBJ26/3jpCHqCD/Ge720IeANgWX0HHx4mgwu5mOisbX0xU+valRBOSplmi09tTcycLG9TpejkRF'
    b'maDDgkTwg0aH6EsOYubHSuv+81Za+1lp/R2pkS+nLUWQv/lnpqF+/ob4AN31TEFIAaoIwYCBQg6yOM644bIB296d2Wcf8iJ+GtR2'
    b'mTTzR5vWWyoXeB1QiJQ4EPrhnXplVftOaH32fGhdXHhwlYlHKjEI7rPdpcedC+yYHTgnX8m9dt48WVM1UnvLD0p5tgUDwAgSJw+o'
    b'ZlmM/GIeVa3SrEa7p2VIpGfKcUzZcN46pfNrzyIQDNzayxme9tAY2plncmSx04rbrdcVayOIgHbRfudEEgcRASXS/vW15C8tJlq6'
    b'Eix90mfau6ia1faODeKfNYC+om1cBZ/Qm7tQ3w/wuZgMXplCSIDwpOZGUxaIJGjsamoL3DlmWkoJBE/VneLOAMtRC+z3o3EzM+Mh'
    b'ZyGuaGfZ47fTb8u2PDQPxH8sMZ0RmtsSgy2muQReVO51xxMEGErYsddVdDUqX7JnqRGep4rI5eBUnCxvIWgur+QVntE+6j5LZzOq'
    b'oywmjvaiyNeXas55QowYAHZipVlT21fdOt548uxwzDgA1u8TSLQnLMvz3FNqd1LstNhDU4neDQwI14J0KXs0BTtNBYQnA9065u/X'
    b'tKjQEkRVu79Nd8hNVn1Uvc5IRzi4V8NAZmN/f0RYBqphPtBiy8i0uQy/R1w+4V7QRavmlhGvcEQGEXSbkRC0CdBYLiPD4Qiyj+oY'
    b'gF73OoOJ2WnuKAikUixgqYEg66eX4/xA/ISINmk8w/EjFNzQ7EKBdiZOUa3HIzO32FK1ydUmbDlg5pMNjczMOo4l2zNnbRBwJsDr'
    b'+o4tsqVJenzKU9XsBu7cdn1aioykrHB0YwHX6rHyaNOtTL4mCvSykDvPBwFbMVLW+qz4RM3q53U36XwfFDOfvgc02aJp1hv3Vclc'
    b'xxXsnHlumRa1lSScMDFe5W0txJfKCL7mlDoinhT3vnwT2Lldh2FxJj1Ftvg4UUCgi95whmreEEXJC3bajHRZ+j9WGYN53m9iDt5e'
    b'kJ2A56JpYoETCNx4F3c5Ww4gIy/uDuaUQrvkBiwbXZDl3gn0PtEeOdsvnSnS/MC6aufNfLjnrf7XHmZDkmGyM+rH76CShZQP1I0x'
    b'R2bQcGspzULG1U4AYjnTNyD3Rw0Hn3Y0pKU/dDzEQXzeoXE09Flmd51wweAuQu1erw45mVvufdwMCFQxbSToeh7wsM1AbTvCHcQO'
    b'pmGufV2o8tXndMlQdjMGFwf2tt++ruOIZK0LDrF3aTrDM3QQh9QoMIIK+qcuY6i8c+7sI4OwRujd5TRloMAQGKOqnhGxcu1MB4oq'
    b'O23QbWZoq0n9g8Fiji+F+4VehRRZTfoFjDnAwDMTVEKG5Zcl4eEQJE+Aq9ikl5q4Budj0ZEn19xvi2Kcye94UiGQaxgNtIeKnDQl'
    b'BzSCFP+E3IcO5MtFJRzh7W/NICXFpgkp9AgEnk6PvSr5syHl5ht5Jwt+drsZPO3bMYrwBut16hNz3BZZJ4Mg9cBSE+tudatd4JW9'
    b'Tv0W3hrKMRlgQa6on5K8Rhkt9RiIccM38nC1txbIwKH70mMWk2pYqn4TdnIJtCq8Zam7WmjgxA0yHCEV3iGVaKmzBaEezSxMVrvj'
    b'giirqi5VB6hrI5MIjUD7ofB1GMZXh534xkZndnkJax/vL7zNwDBmlQVVHzeakBMlLjL+4zqMfY7jJXWgJ6ZdLYcFPGznRY/kK9t8'
    b'JPCIexOsx7v54SoBMpw5HVldNOWwqhK8CzGW8Si7DbIwXiL9NWKaMIA3k0lQsXbFhMo7Z2lhs9afhCJaAricxjUPmAmsxt5vXEjP'
    b'a56wVDtO6C0scy9vdsItoQb5A2YA/ClOQCfuYihRtTCfe/+gW+WZISY21xXfn2cM4uupxKKdhwbQZlrypdcWEnqInSt9ySIc0pDT'
    b'bigpJjLcKVRKe7m0l7LZZQWTqeSF3GFH7OL8CS0tHMUSLXmWlsqMyZbPHsYVCpP+0EmUGcrDOAf2jFiofG6ia2hi0CAhiuc8huyu'
    b'g7Z58QvgW9hTqrzuPuJ5YqeYSeJq0p9dg6VRZT1BYxxMUMurT7eNkxjNBtXSm/t/uR40C6+NMeJLthLTjMDs4I/x/bUQbEQyBsux'
    b'C5god4LFeLlfEQXByxSXitQx9LLk4o83V9zfVwpkQDl3im99/pXQN1B2nx6pZBRJKTbcEZdrG+qHvSF3blT9XHRh+TW+Ab1hdxpO'
    b'plsrvwSw/LTX3RQSvOOORiCuJDXxiRa+cXKtEYTAE936uImIFvQngUPKU72yILwT5tVvYiiENqLPGa/87ZtK1FdlFBCJLUKRNDq3'
    b'C1NSc2AhXxz/KtIdUQadM32N+Sg6PNc3nmY64tk+PmST2G4QovdQRwXk4WMaLKQbg5WsKhe9kT4iaWR0hilj1BEICAJJrcGZki8W'
    b'HYgzEwvJdbXaeG57MG2tbAsNV9nhLRrcLzWkUbA9+WKbgvfqJTxHtmhdjP7enYtcQSD99vr+crCHMXcbbpWh6xJ6F6VEBiF7t3Aa'
    b'n2QSdq/7Rh1BFwcVQmSH/pUzAk7DBJJVGGyP+t9gaOBX9r9/aOAfGSg3AlZfytQj6CGA0VD2ao/Js0GK6m8TXpe0fHwTMXQERhsW'
    b'upLG4gh9+mT/runE3x0ruLBri2ACj8PqybAgwYKZ7z4hOEf2hY7u/IjUw+ur4uNk2P688M803su/rvE+Pj3H9s/3HF9Tkf//e/LG'
    b'Pd1+Gj3b5vfVcL0N5N10HyyU65RLhTUlYjn0kW4MQxc+EduLblmB3Ev/pJbwdS5/voIaCgRa/NMVOzFJGe4N4nTmyYDZi6GRHEYc'
    b'YfYJL0mA4nQu8ITxdJ8qhL4dDPRo3SADMagjnD8KdhwxsbKCtD8hiXSw5/iD6ZWD+QZA2CyWWVwQ0dNBA0iQ4cRC/tTck9tx1S18'
    b'aXlajSL/1P2FLdoxPUHFPoxg0BqUVmv0CamrwKw5da2vny9pGeGw0MOqZcGEXq76By6PtzPLSkg5U+xLeNuPKlcoyJDpuqlryhSX'
    b'ha6BDKD360StFF6RJQTQmB7Lhj6EJQolV63iLU25HouGE8k7J0CfqjhpoU7LQAgjMEBsN1aI7hCu9iUnGUM875l4u+8vp1xnwAaE'
    b'lmmXKC8anNtTsSl/3YGD2nLpFRZQalbTGUvC7H39zr1+vjxYgtsnu259KtMIpvuzhr7FlcedmICRWX1/CXgG+MJ2tNCQzzKYdQr9'
    b'HftjuA7kV7ysoeBQBeXr/eY5xBEbGkr3LYBl8m5+paozIhheAKFwqLkzPRjlSHCjxcMGkDt9UFWkE/n9ddfACIzXjgYWi43qPV1O'
    b'vSA6I4IPzcGuLD9KdRs9AN8PBJSDT3pIkurZo6N919NXQtoR2S+HdxDV7Noji3PJY9s0GB9o1zwV5YGakrfR2AJor6Bz3t8BxTSz'
    b'prISkH34+CGp0jVvQDGjhTwMkttk03BL7/OQQY5s97ABrXKkQV/AU14WkkzKkvIZtD7JPXZobPdLLqLeost8cfXhZX5i5VBYAqeW'
    b'Pq+4NqynUgzEdDx3LFrlKESuJ4CFvNJ1JV2OLrL6zMNukj8uUxFUiUL5oepQjTiofctwB1yy86YbNfWo9NddroTVFUccyX3Ph3H0'
    b'EeWthfRqZb4AzfzJbjTRrS2hCVMPgrY0zXCLz8Rk46AVeD1xYtGcZ8kjBpPX0cdKgAkG0YPu667tuQfRDGiuiCNIEO5AdqoD7wPm'
    b'AJKavXpzxY/QR96rYcWlzGjxL4wWWXG08Bn6zRfXmXVNR9yz4kPIUxpqCvRgF5Sdbq34dwZrMTAFA2gTrhJZCmxfwHY3/H4ZOM/Q'
    b'WccMABHE4yQ4VYXwNmZQWoRfhMB5ZXSVUiF08BGjm/PpgIA2RiX6Ibp+XwFHz+jGKor7vFVx6ivwr295fHVQPuC1xscsbYD6fzh6'
    b'9PHlDdtj/SHwbVlwR8WCDpma9OVZYDqNeuzPjmDsU9xORlfAZchXgqiop2mp3U61YTaELRzqs2H6Q7pmu6HcMPp08COToJXyWpjO'
    b'dVC31W24dKQR8sJWLmK1fAU2nHJvRg+5B2zoly7hLqw+3Q5uvJTL++MFJrO0C3ZIni+WCKiKW5lbuKSCQDQpBPGsThxijVsIe6UR'
    b'0zA4A98+VCE8o03B4iV5GwEtpG+iH1PxLq03zMyZitG8WSlJXCU5R2MrHaWBj2EeFyoVuHyuHuPby/0Lq6OmArLYaE1+gg4DUPw5'
    b'khQHWvwkEn5eYdII6ZUcZT0PcQ6Hhi255UTxR1XY0xT7W0dY3xNseGHCbeEtA6kr83wwerYIoRsC7pMLE7SsXxG26WBUIRwRlhPc'
    b'IRj2qfqPTdc1ew2d6YlqHsZZZLlpJ028RhDLYUho1qAmtMO82xMHhMzubZk6NFmZw3vpz7Xz2kcvNUSH2By98Jd9ojPkuFnV2/Ql'
    b'Yls28M+WMM9U8CMtxlSrp9+0iy9vd3xlV/7xAkn44ssZWamtItac11n97EqkZJiwttyVC+nZtR0Kq1kxg1Cg4OdT6Y4wRGnAJvWm'
    b'g4zKozw1jOcYH/FwugtVdwmQwJ1aN1UFcDikNxigedprLXTtFeYQnLcN5eZ0CnNFyj7DBYaVr/6+sgVTJREeYU9O89Bi4JTIYk0o'
    b'q4UR9I3dQEO7UCpZlpPd9IBsS+a5tz/+OiPh09Z9cQ/I0w5rHcFxGO6U9E9Tb4XJ7F0fJBlGpri093T+bSKCBs5dlQc01Zf6Yu06'
    b'ehjYz+iK2Z6srzShcy5t9JKZLQR2FKW1ibfWgYZ8MO/Zsz/fcWSsjkv6B82PxIZt8rYyWcLdgH8fjtrCtabJs6H3TIllaV2prrPd'
    b'SA0En+MFX3iLtO2VvLLLB8QDsBkjrttF+4z08oRlI++1pMgWe1io8T2ds2cJArrUS43bHZvYCrkivYpvuf6+lJN12eH0cH9fLv1i'
    b'yeid4XUO87IABkhf04pWEklx0tKtijpoVVrSM16phcLkxvvjKanJaqT1lPlh/t0woi/JYvzjFV0B6NhAUt4JugZCYakDDIeccqCi'
    b'jF5z8nfxS0Jb3KFTHkCxXwrRU1fqP3LSDtKHJ20YQ7WVl3YH7Q3/b++Xg3dWI8aE7s5mFxJGpiMjJrq4kFPPzUJrk/OS/mRahg07'
    b'qZnLq0q+myeIFtjbBvg4Mi1yAxASUzQb6CavXGUmM1RMbrQ+xY+Z7iF0Yt0BnNluQq/xA5m63tBjskoJFtJtW9yUMMaTLh5jwZJ0'
    b'7ipWtXM+j+vtwaC5bwdsKV46Z7dq0jslFhPCBEiyI2eHC3qu9s8LW76rUMqqs9xdvlTqlNsp0ppXLbmdRoEm6AaS8rMHoRgxLIgz'
    b'JfnFMHqRTOiZnCMGR4N5vyiFxByTk08PpYMaBNGZUUp6gz3MAVlmwF1WwT+3cdu4xOanK2T3qKWn9ghrBAf9yvBgZIHp8likKy7Q'
    b'BW7HIqnlTO52p84xE2iylMygBMwEMrTisgKtjuXkyA1AZ5wGb5uvmWWB0tn7t8lAPjRVQFbSbHMA/nISAn3ZEYe+yobwPqF33i7n'
    b'OxhFMIDtj4+eOTnqyXjYuwxz1dRhg4c5AXuF8cKELnl3ur2O7TqE1j/m5fTXqJZ20urUWMGfOjKm4dYHt4eKsO6qASG8femCS6mS'
    b'4jY55FVFGMiw50+OMYnaaSf1E9H+2ngn5/nG3myhBB7MGCitdjftmHauKliJrUNgTpWE63A3V6th6QWnWEEgVx8YwreczGMhMe5G'
    b'ecGz5y3issh797tbJku48ZeGVHK/iiQCPzpaAcFRXkKWuvct5ROJN920FYYbWGlbpFj3sVEbjQMfz+rowkDnkd4SsXtTvIhMnalu'
    b'kTVWDTyv0g4kNi0mzTzfF7YtU9tHkCRBhzZ46tNjRYVo7IRZgDJSIywE3/m1Uoe+59khI3WKNsHKdUQaACn5Wl9/zcuXOHzkuYBK'
    b'LOHxpIJGa2cwEtr8Us+Qi8HpNattepX8lHdLOGzfP6LOMXgvmL9JeyafqLDnV/bIqKugrK+87pF8pKbp2T6RHADKiU+rHFYcufEY'
    b'6eRBf8ElGyOt/eMFQFV2+09J1H6s32bL7cINVJKoaQkXWf6N7TEU929Q1mm6iMyfVc5xeqoDHF2HGnXFHdAZqfVNqw9xvomdgDuy'
    b'iAaZf8pcW23r+fSO3W5gPCZVYbLcfI+64qa865uHaSL/kQTyiGEwipscAiuSImyLpA2CfJXcGXwSLGoj1NsFblXqQUz83d/8XWq/'
    b'bI1XLsseCpyTiS541BhVedG9uGA/gZ4qsUVzF1z7wfeqOQRUvGbqh9ocQKo6ZqF02dz5TXEd3zm20ooxcuOqRTr5ZqDH2QVw5chA'
    b'b1eJoGrtS+829K0Zy6MQ5CUIpMPFFRq68+jbFOYUCVVA28GVtjTEQP68esBT3YtWby0+kVAah0IwNd/NNtySvMVwIj87ArS8xB8i'
    b'ENidfdxk+WmwHH7gfvSfWO6yRGV8TDoZevePXAHDByBrO8sNVHYxfu2x3NBfKIxn5mt0GDjTqd5IbARiXMZKdwg8GJvUG7PA5c0y'
    b'7W4x2JMYLrrN7clvkgY2F1P0Jpoa2fOWd8xRygdYkP5c2DXb3nOEiyrTnxcsm2M+foAul1jiCULtnMD30eKgX8Tk/kuaJy73itQ6'
    b'1k+uOtLBKczWM5ejN317gAUkl75QkkyeHpT0AIZwH2zi4L0et9kDTIgpzX2DaoUXYsuBefQl/n6BXE7WByvPr0RKdZcWv7ealw31'
    b'uL5m5m4VO6pQ3gYtB3d1hXG1Zn3wlqsvBQdcXdYZjBBlbpuyNllSOPYuJvIjyksHecI7ecJJp2wNI0b2zWVZE5NtV+aEyd0CL4A1'
    b'YAd66vtbDVGit31Lz8yN5hFNlWx1kakD0795fMk+aQ86eojHhQft9k5XAEXIh+mPuf3yXiKy08/OyYblk2EuIc0Jqw385tGSkc5r'
    b'm+ZYi5OxQ82w/fG1vQEuWLpHXlNN3VQHVJt3PUkjEM5rT//Y7VqfwQ5n1zeYc70noPydtZX9qlvCb1p0BJCRnqJ3jQGJOCtTa8Jv'
    b'TM/ccBdu7rr3005CQaFmBEZJEX3n+wpz0NPh3HMlI8Af90KKpsSAe7xy9VDmLtMB5kPes7UGhIwpP3Vm+3sEzp6jy4LMUHvgDKz7'
    b'6MonOIMIdZ+VJzp56mhBaBmeYAmLbPVzmFIrGYei7s3HTcy2PetOG3XL82X2kCijf4tm9lNkJ6RwJJ4rg+3W9rw4EZwt65U1A5eR'
    b'wM1YWlE0uYq+CxK3gckmYdKh8lM0af0wJ7JreT9gxcFir79ZBYOcm6jW2Woo3S65iMuaLfIqyDXVg014rnJQnhwrM6kSaOvpsfc8'
    b'9NdEXPSVWBC/xkng1+f9D3XgsTtUjkWb005VcQhOl3sUti1fTeZ9Az6zNTL1FiRNV9JED3LOiVyoMs1YW4x3RgTVUP9lbSG5FR8x'
    b'aDEPEERd7Swm9gShN8ehprMSyVdRkyK3VpX50Xkuq1sQ/scPP+o05gGjgeNGnKyra7WclPYs6B/0p+yJF8V8coiVTBjF9cDNaw6B'
    b't9N8Y2OmFAmqJ2C36IABeoFcum/6ygP0amGGBmJtyUrjaW1Z+ndSnoRhDE2FZ2cIYNRB310oqoYpTE8j+s9nGKrgsa1zgDHwBqb8'
    b'IxaXtrlt8v8KgKYagKYq0aW7AtBUhje3Bkhop8fCSWuZrkPpdfwYgBg1Ktz4GkE5h8VXDWAcRU+qUMZJf3skp+qDfDbXF99PcXSG'
    b'zozQU/jlrD7XB+mLG2MUssx6e+i2eZnirlTunVpvuMV6MMBomaFRbJMW1RpkrBNMyi34T2vn6ResFEYRG/K8fZHOqbaXHqqzeW7F'
    b'6jPuF4mS9M6f5OFCwyIzmZCdtpFQwCTI3qaZygf7p1UCSifMsjlL7gMkSCl9+DC1g/LAUGSEOoV4T/TWnZFjS7ftfQYuGJ1GlEKH'
    b'B/wGIOi6pRSRoZJo1KDuoKHjILMewQADuTWc8lElq4XzTfhJVW+7IlCxn7U9GXJ6lsnehTxuJfKaw68yF0xR6NFPHITQLXqi2SKI'
    b'1rROBiUNW0QpUvLMwRfelBiR9gkqKWs9Adoi6++Zi7tdTWOGVOtV8axrKTvl0ks/gaJEdwzdwBbdWRZZhvBW+Ht6TNCWFvn+9pns'
    b'JbguHTPMETfydHXQ7jx78vgVUhsM2S/JXgk0wsAiPKjB4LMgH17UhWfOJmgJnNQlEQeOi7Dno/r5d+62r38fUg1ClO2udy0xzoeJ'
    b'NdcXTPBEUg+27gYZV3LXnLmdMMELuTcZ5QJMof62PJBI3affuJlsX4E3qc5vpeWwtwsAQ9HBlR6pouJRpSHQ2LYDhYAHLzSuxg2O'
    b'ji6w8xxbiRsVXjaDoBsm5Fhv7x2RH86OHXRoYm7mg/0axwdLZz8JWLbBAOmOV8IMvm5ckEMJt5KQqr6pgSUX7xXHsjFGxjKpfvFC'
    b'qGJJHLM/M97hH2R+/J5xt6hpP8do89i7CPskEVppuO+nroB9haOgRVE40iuvj81qleQkB7phybtwutxlPx5OPuhY+iHNfphXEaOW'
    b'yJ/T7cgqR5OUy/PiiTwQvDpMED6smBE1P4KVtClHNHftTgbc78BxdOLQTr7pNYcHBXvnPQoIrVMWR/U7zZ15WY7R/xF3W3PPXv8u'
    b'ORvKhcjZ4IHwF6vhHeKSh95TQlMRa4ER1uboAsya2qVOZQlJt1GfNetm/hXExEkHraQTKPZmT0QaTnZc0jANx/hofFUgLL1/ULJH'
    b'XPnsGGqIy/glkyjsVE8mTVJEmNlDAMAavDDBHqeDBPRk0fdvcceiiiFZrpkYjvX1a1Unkpeex31FE/ClSyhjZX/yykbDIffuyQWs'
    b'Z2d1CSK8+Ff2F2akqBMS55w3zHohk4G2+OoYth2oX/y0jzt4CFMMKLk4aG5JuOrMN0sesEJjHoO3diNo+hzIlg+qIf0Rx2AxwKHk'
    b'8I6oxjd4SMxXRoJeeQ0fy2npXX6QzAvFhHBIggdQ8N54bJUmY7bw2xEKE9XC8Hyd0syVcmlmusiTsQm9sBQQmt7WLuM+VXvc6/i+'
    b'Z5Z0pJCQVkmgfuiPPskr2iDFdxErcba8w04sBRnn8GKGxZCf16xfLTw7UDrPG+Qtk2EP/YMRF+SdOM8k6bRT8xLrdt8ep+q7YQyV'
    b'3Ec5icNNEnlSesBuY4u9jPafGgdJ/KHjmpTwKk2qoBpKFJmS7iaWHtgTUzQshkeanSO9UWIe6YxICnMUinPWBvJ1nnJmFopoes/o'
    b'8R3J4S5Ajs+IleGGgupJwi0wo4ZSW1in0HI9TfoGa2RBINEqAIOfXlkLVDcGmEx1T8pbcamuQIAwhiMN8HaAKEiE7b0/0qsADC0W'
    b'7WcbruEiPYPHuhN/rpRnFiWHwNUzUXDoxBDCqL9cA/I81d/8uCcymLzpFwXyuXDNjxrVGgUwcM77APbSul7R72b0fJYgVU+0DS+E'
    b'e8t9T3fKxeHu56aKswh+9M9Bo2C1ziD85MO1YwM+OgigmH4DHqvyWvyB/92A/3Wga3kfcQEMpMBiXs8ts04NzQNqYCZL14XNHO1n'
    b'RwgCyHxKkUfSzrflyOH3BUWdz6/U4+XmvWloiWAy/sUrQXxkMWyobUucyQNwMcglCV2BN7MANaxoW9mThso7xwdFTwsn3GbmBMcY'
    b'fOzA0IOlwQE6WetMV0GE9PrAVV+/Ut0PewA6VDcePpMGTI6aJ8bCzKLD6M2i0TWPIWvAZvMLoLRr5JQ0UMiGfSkWquS0qhNrT5bQ'
    b'RvjXLzlldcSBHGOg8QFS/CPp3zjhDHfNEr66CbW4A3OLbRAH0SJxSboYweek44FDrmmN2sbuCdM94ny4UbZzHa28mGQRT/wNZj+Y'
    b'v+cdjTEEGfJTHoCBe8dcORG2lSDJdY9Q9wSn1xG6iFXYzymzrfMU4i4WYSH9waOtbOQSAB96ZJiI9UCVSIwaiesaoWnM32+YfiYw'
    b'dQkdIDICGnbw316DRfi77qqngvkKn0DD9sGZDlZW9SH1QWSfhECA+7W/SMAfHw+xddsJxUGV14zKznJ7WccuXTlirwfnp34Y4fcG'
    b'dAlHdXjPieinb0Fb0hHLEiRCwSrMy+0TQs9CE95vGYFELa5ZLuUHAInfxhsvxUc4U1j6nxckA0hPqar6mKI2IKXQQw5DWK4KF8Vr'
    b'ibmdHohhoXtlUvDAQF3nfnmZRWL7b/CHxr/FH+oaxXcBynEjj3samVhYyScHL1gA9+pUfMklAq9cJU2C0CCB050QKfqQluJZZlrf'
    b'nH1Iq6S/SQvIgEURe9PeG/1+JPZ9mOrO6sBxSlgc0DGetN76jyPFFrimtrQFsf3SNKnNyTu24dKL70lSGMiYrNry0hKCjklTIAAr'
    b'UqLCdT8otEVO+npRdnGGGE3BsLxv9M5cC+ewjIJddM3AcmvUTjcOtMzKtIDjAQQzXD+Yflp6apcEvyfvqcabnVEFNwlbA/rzGlmz'
    b'XiwpMIXWj0zgici2DZ89DHm0onEr3mSkdJpFEMJabDdW2yoaj01st0actzC5zodRNnp4D3ewpsGg+0ukXdblaWuiZewq1dCR6cNW'
    b'b6fiDM8/TWevu6Dm57vdUuqAXg2DIZc5ZQqIj8gDh/6+csfPH/EJGsUjnIf1TETxSmxBqe5oYyD6efPeQ1JtkAa2uPewtHEHt0dl'
    b'kFhuZKAqvjEmL683Cavi65ceprBcfC2KoQssoRTUsfZrnXAENMWK5R2K52r2+vq6Us6I2pJ4MxBYB9iaDt9fL3xwNj39wbAfcRM6'
    b'qeyBIfemM31Z8tyZOQu4IORac4aKIj602zvSzFIp0unlo0FLPs8OPsk0EzJkIeeVrg4TamYLyeBNS2IA+e5+am+THFgDKa0HW0TT'
    b'usybVlxyMJOzcd4ECtkIpTvqr8ucGgOhFoaMJJ7Ax8qT42Faz/Gr0eXn3NglbU+5vrQFYKcV7U8tuENcOWO/KY49J2a/LSaCB9V5'
    b'AOF4FEdrzB4marIvy8SVikZdzeUFS4+TUSvv+CKMbifOWypzi4LJqCXPKkaU8EZqHlVnorv+HScVAV/LVb44Zyspug7d95HuX5QS'
    b'WGev6EY0YcRLEpWYlZIWPONaBu6gllou9gIRQG89A3sH5MsTSuyrXWU4M5WVcv/YaOI0uTKsAwzSk3/m1cAerfhIc3dpcC+pkyXu'
    b'FSYSgKuZRqfIMCrqfI/U7d1/BQB7v3ginv5kbHA4BUG0Ht9w8uZmDNHZAY3eWewIMpCBz3CcFlHLkHShvdoS88rJEvt1rxewq9Dx'
    b'JQM2tuwUHy+15SIAAbL2Q7xafgGVaj99wgk60A84yUCxv0iWWzIZwFViwXr7glEU77hCYoD+XqLqbl2Ixh25MeYedv6CkKXKSI7L'
    b'Kd3A1Kw77AnsPgTRc55xvKUtu69nuQm0iew5wK5F1pBgygI3U3nKaKjbctVInbuQRV4M6OaX3dMJ1BTaPZQ1w8ckAtqgUtLI854f'
    b'xEC+AQXq8QwhDnDy+7DSdhfbtRcNNgGtiFodOk1skYu4Ejv6fCZFKFWUnvi6mbYhmfdu7PN23yWbrfVIYTA6blgKWoDA3iLxdfbo'
    b'Ec2c4wHumXaI87OjByajahDED3eDyH3KnSqKYDOHg31uqQ7u+4SSavsLoAsgcAfqbKmEcXBDI1MmG6Aoro/qtYGwR7rAy//Ugg3T'
    b'GWJ2Afka7U4MfycmjiPKXTuiNJaS44HA0nRep64O4FiDaVh/JGXYCUzCU63cbpeJIYc34ah3v36nHJMQ2wZZ8wL/wKWWRkXLwC+/'
    b'oORPir4hqkzvT3+fk6SL/QOfmpjprETLASMC7ZDtzgp48O6VDc/6+x3cBHQPJnyhmod6ofhnWXL5Ss/r/cfp+fz88z9QHI1//kfZ'
    b'e5WP8ZCxjpXDaLFFkxktguXzM/YCplQUlS1l5yG0u/yLGGBc4DRG3HxamEv7bgrN8ZxX2cU46vjqyy7eMu/Z93PzsZtvyhbypEWf'
    b'jEQo6TNJw4YIl9z6nIwBl28H18u3Cew9hz29FJgV4unSst8N6cxu3Ps6ImJwoKr/MgG4VVXzytdxhZZ1ciIsBC/CTYGqdr7YlnF3'
    b'JoPXkmwIT+uTzOPGeaPjzQ7oco8q4SMnL54C77W4ya1mI1PU9PsCP61weXicuOqrOsXLc0zP1OkzI+q+EiOJL2UJ0q2OMjjIgZJj'
    b'XA4kcKcFDZWj3dQSWjs75HD3cBXu3zDsEjBslP9K9yE4xxp54lCZkXApUXM/G6/RREjp/rHlubExSO+hgyPNv4NIpFeyOub4pYL8'
    b'fKL49nOc2WA/jJ8/KorWEFXo+ZYgmEVVFAQsceqL1H+CwqLHZJmwY4lTBqoyXI01tx+vgN2enMSEDHRj76nhhBfkymBvSQd6cIOM'
    b'/1HRYezs0J7SHsCQZ0ae6h1bosb93P0I8mGYet4egJRUSzhdsAfAkBEpvyYYIyb4Vg9PRIH8Jmfr03ooabJpbx/JhY+3ADJoKKdl'
    b'fcxcjzn5uM8LmQSuP2FL1qWn6TJPHklW1HyzWLYDyuDnfhj9qGmC+UyXTLRiGTvNB2SXzF5Uh155ocEwt+v3ePXMH2GAm3QjnhNJ'
    b'YY2pB5LRpHSh3IHYKJicEws+SQq4KyzmvOWRbUQYF0j0hQFxylsf9RyZlrbsCQ8c7hmf7VgbhLixSZ2JZ0Ruwu7mMrIpI1wC6OsZ'
    b'Z+2K7XLW1/RjeFNlg67p4VzPKSHjrcmQRPtWVJbEsm7+ecwEPl4aDuARkjOppktp5dF0bRXgn59n9fH7ApSTqzZgUBlItDmlwK3T'
    b'dUVMgLEc5uHjRBRXT8DPyOeXtC6DPSlFhwNKIgm6PXZ4sss0tLjQMm/KBgj5Q978jh5DdSTFdp49u1f2zokLcHVY21a77c/aVhCA'
    b'p2RaxWIeQbqTEQ4Wmx5EZlH2YweJx5KVdqdTfh0rymoD9rWIvR+cVQFirBmkWQXWjgt1ANjJ5K/IyOs7Z2Iw4jaW/R+If9c54qZu'
    b'qHn39TiKiJ9X301y325Ci5cox6eco/xL3dTbUlPwZB/WwsLtyz55e401PGoPz6E+wzXch5rnvarABrxlGNRJYOlc1HGm1UXj4d0R'
    b'vbgrnhUaDi/bZg6CseZKUi2EGQbYX/UZcPz5DNXJL0SAqi+E623fEHfhnuYGTXkFT9xEyCzvmrbjiXRcy30C+nvdGuGKaxrhur5C'
    b'j+BwGBGk4GLIlhuzInmovI0CPLLvQCRpp5A+zfPpsCHbxjXogk7c23QBCJXjc2/bxb2OA0KVgmNPnXZEupaFTidofUiMe4fvQqWJ'
    b'5oAuAY9I2ZYjz6QFcwHa15t2v1ynrknkZAbZ3xSHjGhc0WiM1uAhgLr4eYGaCvcDxqs1yStIEP3/7L1njiVJlqW5ofghnCxm9r+N'
    b'ke9cos8jK3JQmOquQqMTaBLm7mbPVEUuPWQib9Q/NsOL5WIQp4oEwyRWoTcGM+93xg4xsO7yAUPWOhZSB+q7g/0ULoaodM3gJTJ2'
    b'YuaEslAS/CUvflxAUfz+99bf5Y5zgNf0ZTXaPmFlZBBSV1nqg8Rt31/8+d/b2B/Sw4jGjt4S3OaO9EJNhfTpzk5PtgfT54PH8PMT'
    b'S6G03GaPiZJkSnrXIVJMLaFbQXsA568nreY00Bk2/gT7977za6fHcio/jFZkapyJMyVMYLBNX88f+v5XPZXlgYw5LfBbGsJvdOvu'
    b'x2JjQuZy/7slf1+3nW6Im88WQ2xEyDfObdWXmAdHkG76mmG5Bj9NjqgjPNf+9pUXPX6/qbLMFm1keoXOanWjbnBamntJTGI5kt+S'
    b'Bn/sXBQTFlnvK32nyAPVEfX4jsUlE78pwz8f4PIuXind3SiWAe4Vt5cnHq8Z0r7kfWJ5yWyVlfaImd77M5KqT2jpxhWT3FdZI1sW'
    b'4FCAs8hj5H0RnK3/4vzNyLi5qjvJUjuyGkoKsAJnkiWoFJtj2jCX3giIVFcDF0ECRuFrdewSo/IF0nk1g/loTzkx+b47qgRrbLaZ'
    b'mpuJ/ZXj2fkR8nhxo/nr4pLTbm3ftjZmHBXPmD5ntuB0o9Xx77zgY+EwMC8gVsBe5iiG8UTpZUaL3qTZDvBs5riWNzNbkh3ZrGzp'
    b'ceTKkRU9HKEoAc8UKHwGxYlWWFrvJ3q29683vMFYTENRwHk+SsIl2kyzgsg4L0c0pRzNgbCGfhcV4ZCQ+g+ks7m9hwTrD2HMlrc0'
    b'JcAyjgVLBITo2fr9zCdRMfZFldQICgxQViNh487LBcXbXD0KxBfo2T17OrCqca/rwzL9/lR1W69Qpm0PQYyNVuPLoYnIbYAzCnc/'
    b'onjHT4IJa0zbYfNeLl/ACmCIqHmK2/jOFPJBzoBlBy+3khiem5OCSsP3hVT/wsQNnGbCx5BIwz/WkzUjAuAPQPMSOSDIwzABKS7f'
    b'fI3ai5fOU8LpRwSM6wAuVirIpUHosMJ+3N8vfAPWYfpfMs3txYsK4fjhJ+YABnVdmFZexhGfKWaDU4F7iiHhq7tXs7NvNYhq6POS'
    b'NVLM74pXPXaOYzS/RV0zpuxs7FnCGiANJhbWCSy7UisF5nYNaxQhfmj+CH03AT4NwVyYZaFCwMPuZ5Rksr3kvtzRydYu+0qoLrL5'
    b'YJEOBiVYzJJeu0CEcsqKJhDFfzClqlGni0nfWxB+AVHIlkAgCxjo1Cv2aph6MoetDlJFSQXHoxFk9aFWyK853qRUhTOXqovtOv5W'
    b'PkHdaM0UBxlpQcqQUZY6PnYZKFAgxR5jFmCwL8DT6Pxtgtq6jgkaIEjPdJe9NLAtDH8fxMG5cpV8OwkwHtd2tDDxvav3qqaLauu2'
    b'AWiiO4fdCv7frzBN+fkx6umLHEpmTV/YMkEWrESII/o2mCxsf69NEHzO6QcsMgsAX6d0osgrS96VPwnTR6WNtjxbwVdsyNQyOr/3'
    b'ROaAgT8iqkNafjHBu8XJY17S77u5k8G23otdAxOha0xBHjFa5CIoVHHf+eOXbz+MsQBHNi2lboY6YhNEYGAX0ovJCYpk+oLsnOHR'
    b'+c4/o+IkkXZtHgA/RMbF2Yfup0TA/fMLpo28WHf4KBzO0GT0XU/6WzfgH9vNfmydQZgftkjkJV6eYyup1sfGf/Fmj49K8dd5TcNx'
    b'l1mlwyMjm13TiBaOWhrcMwhldoVjTgAbKZhep37PDxPVVk8h8gkAR5DJxEJgAoiHd03jVYaaQNluBv8q/rlLybEnp7NLLA+g4UEN'
    b'VPs+yX9EDKh1s+qRhJ9KgF6+Rdp7KAWQi1WzpDaG8DaTZ9r1sgnavklPxU+ZGiomp1rwzhnsZHo0MyD2YvsKxoRw91g/7XzNwTtS'
    b'bc32FVqdve/kmh/ME1hhTQcfHVl1vg+wsm2bzIcvTncnB+8bypubdKl8E/X7XrOgQ2gKePu1CYKZ6/IjJeqfbRu7nxfpo5vf2oT7'
    b'GEPdO5IFd5rCpLp3oLV1xaaMC1mocVsUAIw1mF2PnLIPzUHeZRjZvUOP3/UkbYFRyv7wFnhKYfo7U62isqlAlinuesddlbGtKVwV'
    b'ogEpyuyJrJ9HRqt7nSErG/SqQKXeFKOaKIU4A0nrs9eMXffdVfd+3ndcxVX3ppEJQYI2t62zOTzcHbM1Uz/f+RvXUo6mQ/eojKoJ'
    b'0KJhee/49E+2ptjkh9AOt9kAC42OFKU8P4kHi7sNGyXETKgxgZq2rPRYdQIXPi5YL4fkUUMhQaIzsDSYk95ovH5/ijJB48StT4SE'
    b'4Sb+xh4iuMuvU9viwQfEdMtgZAXd9jUsmNss7+8U+d/ZqtKj/cr3w0oA1EfATDkKwIlqdGcXvXzandi6baGh9/q0X5FyC5VWZ2QB'
    b'nnj/j2dybDrouO1++B6OEsR11JQNWCww2gvdEXAyLzy4qhHVH8hgAliL6u/nC7kxqceuPTbVWAVVz+pY5gGRHVG1X3ztdxR/ex3p'
    b'/MYCBQQ7OIwVckI0C9gipZwQogwvQZWyP+3mXS34xawXmVxMJPxF/34GlfRXGguJyp5iO8298/oicr2i0pbdwdSvfD/SHXISPoub'
    b'YpXhyJcKIxXydDGMILvySyO0S41insabFGQdvK1P1L+ekUtUSgNs0oL6DGTLVQxfQgTWK8Gqm5jtOZF0NZFGFf+wh/H76jmqg6Mc'
    b'TgSpWK8XB+8IJkOYjG4FoOnKULibTtBdUY2hfvsCuE9F6a0bU4sXIFe+BVLhO+mBYWQJh5LpSJj9wMDRFvnK8wcqXDcXIpXc3AIY'
    b'LLGAeQd3mAkgkZjGAah7XEYEnM0IPsqyi4pAa/0H7/0OVF1RkJtmS4xa3m3oxp6dNWsyGnMQRR8wiuanuQAinbZQuCfERJjdYmtT'
    b'5ljZaYMo76FuIFlnJqjH4FYu0FpF0t5Jdxae+kTfBtjidolFRasNJPgYrYKIu2jUW5kRcKGqwVUpf0fsD++3l2hYdzR/x+/Sk/tm'
    b'2nebyDyzjCywN8FhuEy3kjI43Uv4ypZ6YogINqFH/9VFubvu3kFKxZmkLPeel57QCxtrxOxUWCk2lnQtATPlA4ufl4Mx9Ac4Hynn'
    b'VwExDTaqN2WZkVACAtb9lUKOxVzEt6GmBwRO8faEcE9e+MT2o0SNdhHrZhOQ85Mtw82W8xOwQDyNZSWkjbrmQUzTqsxBEkfcGge1'
    b'88Owa+PfLkiEXFJFhaqo6yiootoIQeiOUlFtLfd3rM1QdxzHtFV1Z/FHrG7PqxKL9cB7VzZpshJriNDQU8APpYYho7ThNRbyb1L+'
    b'+GosJomtJHB/vdMudf0wf2GRv8IISxGZfgn/1ai53hVj1pS4fazDXD+0SkL1HQascSNmo72Ix49nWeoaMMjAXxLYgGFvPYYDUjdV'
    b'pOpUUxWmckenzLKigEKT612sGyznLjwuKLAEMiAGx+p1rYQpYNaCWIoXTPegoH5cAVSLF8kkW3HnkOODJYlX61TjGBvuPhL0xsRi'
    b'u9ehF1TI9ZmJgRVU4ALY3P/qgR1n980rOTpj90n2mM7b27gq/1DDSOgVwrFt8AG392CT9bkIQLEMpdtiRZO7cPhV4+ZSi1HrKwnK'
    b'90YYHjuh03aj+IiOdr9lx6ZqM3KsduODVn21VJKlNBCUPlGKcuekwIpw3LTEXabFovbq/QvSkGt8UksJ7e2AfYOaIw15zG6Gm/tu'
    b'OoRFuwe2/C6wbW1qMBwD8zrIaQLpKEaxP28rFIRZDL1XPxOGKpjJPn3E5BNhnQNc52fyWYpf7GWOLssnn/ww+B2OUWqQCNHl9LYb'
    b'ZVvsPqIeHpIqQILkRJzG8gxMdMuoDIKJ/d+NpRdPgD665xrz56faZASlYAeNqtDC3Rhof0JPxNNAaylHI0XK/6e3QEBMABavzr6f'
    b'/DRGCi4JavJczL9bTMgnHJLNTNVn6FO64gXalN0xrbg3Q8Bhk1zVS1DPDqKJAR86YE3gk8e9nKeI6W/wVKhzQ0gg66EXk89CnwZ7'
    b'4Cdnchm3FUm4vx9YsyVkcjcFx9lJZHvvEgc7mE7xMljP4dFWYv/Ibg5c7GqBCmcrCy3LbQwJgF3AEZ+isjRmGraxlLv+PqT0WWKI'
    b'zGyFFMbcsma9M2mA8X0OciaZD5mAdVJO60UhlqO9JRvg/Q6vDsAEvKc26iudAPgHKIGVNVfI/ezRMKbifU2OMWuHji1Sc9O7GjQN'
    b'//grAFnewYYj77vxyT9C5hMxnfUtG18ZyG5w3YSRXjYPK6SeWcqwiSupH4W+zcAZsTi1iRAMSmT5SJO9P16xzUIkZdsrEbbWnpar'
    b'pb2BSP4qbhbHD+LBSUD3gzEavOEfYYz+x/8AYyzTLLCmZHq3IXS0jZPRR3MXLFAMkALKp7xL/2jYa0GNKYZw1PwqM0ALJOsVufwd'
    b'simCwk1WHl39McENzcF7laRmqanRWFWXFscfIx2H5TkI0BnDNzRw0ZeOTIDYNRDCHL4hcL72OeuDpR5AE7581PANGl4YADWcx9EL'
    b'oF2IShzlbiZCPUcmDQD/Wi38c0BRTZ/kcv4gtG7jQ4mn9/PHZP8lsbMeI5f3FzQr9v2nqgFWBBTusSEDY9S1ro1qYMi79pq+i0o+'
    b'Zid01QacYprHamc4nkscukOTbWNrGuwuG4VmLSkN9p9f4AoMHLWmLeBFiBvAGkZQlkRsZNE9e+IccfDbLXSDZdEpQ77Sv9KyHNeJ'
    b'fiEcjJmTd5u6WwgPDrGAFjtn+O1M+IzHJofV8C6Dnn9FXXl4+dTiqWAPZQML3BM9eh1ysUBoO9pDlJBB18VhRKSyMmkLujpjLAXT'
    b'YMYIemdunaYQjEvUdW/ndzJfs7Kmu9mrjCx8+9syf7G4g774QScvfSy6uCUEKCsiQc0IAzbgaYjTZgVCWSVUQsL1iO6QylakM9YD'
    b'203Uj2RnCfgr93YTDv6r0YxLYij3JuF9g6epygTdVP34ayyH3BpFnonGq7cglF5T/bUys7OF6NNtd2m83sVlQxdD3sNE6K4eVSV1'
    b'yO7lM8tj7mADAjWUxVIJG0omuMs8o5kXvAPisVPLGVCd7wr7sFYSoqSVmbTH1TV+LwnRg4CEPIxpjLJ8Bw2NdkMsAjo28lgoXW8s'
    b'Di3R7XkARJxervNIKKItaLvEYBbGGQu5cnIXj42xa+Fq0lO1nq+JvyEou867VvGAXspMX0qQ/zSv5rRpsx+tML1Sxt/tioztrk22'
    b'eUdKx+yXbR5AbzNN7d54M0V6navkkFZioiu2Oq/7QOLUfnVlL9xoEakcwcPFlJQlwQwermxTu+GIiTJ/foGRAlxQgmIUsZvZxj7O'
    b'uiXrANPiF/m2vtMNLKGDz+nipJM9EhnWG45h9MkQmgeIgNrjTtw0rKD6IyvOtUfassSEl6F2QXUpiij0EJGzKSlJfCCQR1Op8zTg'
    b'SrpFGxsOUM44Naxv+bQgbZhnl7ToBzLbbi2mERTKX4tqJNh2FeHYAGOo8RH33dsL5TKt23rAOQAkIdF40ioKVzasXGrMfw9+69Xh'
    b'HGpiThHr7aNKVhkf22yPdQ8kT6dVDVbA78wRtFech/fmu45qFDOTefEykT8R51C86MVYx4oNqFO+SOXaJbLVbYSXE++/A/YQkfDv'
    b'S10fUTAMh+Fo/HA6mQWvZdWkUHboBSlLTsvEoMtd07TCxdGHk58S44fAV9z1SfAKfArvScjG7w9R7YyESfFprDFpgBi0GXN8Ju9F'
    b'rI/AW+K7vTAoXGEhoLHHba4SzY8FGPaeqSuckmEr0mGz9SiKO45WrBWT99wkQLiDFDvNQRJOSkrUoPcmgnnsbICtE7Rd8Y6pZFGq'
    b'bCGBx+05GCnfrF2Fftnjqyxpi83TWmplp7hWNAkBsUoDIUhZhpPgygII1OGRUW6M5KHjAYLeJxdxbO6IcSdnvR29lXfFbzJgMMtC'
    b'YMzJ53JFArTkZgOK5gOWa7e6odmKv+BGmHh7uEmTpUcMgnD7eGe4nZzVowmPacu9ef0oLYil6ZIEMwUNyBKa0eOyiJI6VLzLwnxk'
    b'QvLMQa/8Ri7mBdGtNMokImZubgGc7dfH9fCU2Rgw1lVWxHYMQBe4hZLJHXoay9CU8xg4BjGLajEmpGovuN5ej95VlF8oC0Fr/ttX'
    b'uMCy2gt3TpL7i+hQ74PW9gpIgAu7eEmIED9l5fmpCKdp3tJesPpfrjZ94cu9djvAWS+aFbxAfXRMhXRsmuWjY+JRScR+GZIn98LD'
    b'Vnab9rBVFw2hILC3dpNXBdtwdzem0qkatiOZe+ckMT+HKj6JXf65rGVKUD41TIgqQ3vUmDQXZj8ldMAakk6v6ochEVd9CjuJJVSc'
    b'DnACZ/ouWmuAFxaxlArr9Gk9zWHgmoZDcCwRi9qfRgeibai/BBoLO2Em/7l95UhCHqzRqHaGiSjSrw8qvcwpGO8p2QQNF+F5HQxK'
    b'+EGKYX2OUVkgJjHJntOxVRuG4YaPZINCbXWYvt3peRj42x9fkM57Nd2RHlBpasy1diwAkJU6iC1lXYa/D3Bw1/9kk3OFIwgNd46f'
    b'puZtfsN/uDslUJRd0tj0iyWU4ZsZk3iTbGo+XR4dPVUOqF6P9lIhogusu3yqB5P6oFtZJegzlFjmiT2LeRiuGH9ENTf10aZhoQzG'
    b'/Lpfduj7q+aZQ6OZFpxU1qAvr7ZTM1/DXjqm2kq+pnSG5HNj9ABkj767eBeJEvy4dqFQYplSjbohJQ+jCEmqGsGgI4sPBjEWRCzN'
    b'N/uL7BApj4tk7nJF3zyxd6nc+PKAFb0S7hzhKDHwJLIUoRW9Xdzj/Cvdd/wwObU1NvJAsUCp7pqZnWTZb1Aif3+I8sF7RgAYyzeR'
    b'PBLhLymFDQH75S9nqWvowWgCy5zM7BiHTbeOV0NXcHq9K0A88EaWNlQBxEItjPq1JDqDYSPypjtuOzhiCtRSU2S1wdsbK3XOjiTN'
    b'USQMrAW+h52JYo3brpqjhai1ONRTBtuz/Czb93XRRdHCQpFYmwzau9i9L+Az1h/yawmWeVca1S0wa33kWHnjgWeDHrX1rF/R0ywR'
    b's2G9sBqvnwsEbK95d/0cYracw27SGSFecbJ6ROyfT2VjzAlHufuIsmjr23EIXyWnyjSbOHBkkn+hGBmEHrqfMBZZOn17AbSf276h'
    b'a3yE2g5ctkwCFpdhu64GGHn0fbnuUZphrtgAWaTYNboqYMJvyDJ5u9CDWKfY3dvoKYBdkcHsLmVcJFZLSnZVDKUSFKpdEoRX/sdn'
    b'JxawtQM09tOTW7yHZV2O75XgH3DFSvp+QFCYIUREdYWrdssVvmhL766cXOGTaKbx7szxYZgFUFR10re7ptyn4I/Yzj7OUZf5bEOR'
    b'sZxc/TFlKy2nh8hFvB/sOwQEhyaFxs4hNgXdKfsz2m3SdOz3mxUOMdbTD+IK3dGd+KSl/b4alM+Ex2NY+E5uH6lVALZ9jjROpulA'
    b'Gnie7MkvJ8RhxLb5Q6u2fUshHGDOdaCJ7ireXe+39G0vu9G98Z6MDhv5xVfpJcTu/R3OcW3ZYF0ETOeP/Gt3YA0icVAPTVQJvCxQ'
    b'n/ebl6DHIZzwEkS0WgUDBkOCm7kpCOjbenq6VAgSmFXulUR2wiJk6PJBpwnAowZo6venml8kc1q3l5ZK36BQmj3hNYiIIEia9RaD'
    b'ShHb0zqCAw8pr8f1xhpysFOtuTQaUrCYuTQqFHU94JoE4CVHq0/8d0CT6Jg3pdAkGqrGEYgdEWq+7/KNYBjJgYi71rK1glW317/i'
    b'KIoBmWv3frU5SZziaE6b3MESAt46zHnRAOxIc2h4Gy8Cy0n5ncdw40BJuMdm6sqVrwmjkjEbbeXGn59ikArxjL20kfshVlzMGiOM'
    b'sqAt4M1HS9wyflfFaQeaXbwT2qgao6yqyM2wqirp73lhRPAsYy2LpDGKKzU5q+yuFssGm75PU3YFoRsuikKavRppIxuerOQlRei0'
    b'+UDhbUOldGNqDf2xknORFZXDSDDB0h0/iIpy/h2iogxXEWfDScCyC0vNJFG1Hinxgqp3hrP1MRPJF8H4ExKDE8zYNt5pJrGLmhi0'
    b'3rhXC8u5ATopGxkJra6RWxSgnl2uPfH+UFg4KEjF9JJnLFOtdlN5jQKo7DXz/dH6CiOXFsEQecH4p/Nh2zxnn6Pr/VFoAigaX/OL'
    b'MfMc8f5wbJEwr7s32fvjXNP5t+Qds2XedUUp/MI0aef9zen3C3W0zVGusR5h0Yhn6mhf1dmdI9BRBkKPLq6WoH7m7ETVCZWrtR1z'
    b'xM2YroFfj6Ez6Gz6gnJPVp1/fEVV5vdNbXz0ytzmPgSGA30HFTmkpPx0bBUlLR5VJjOs17Gs1CWf4BZpBD5bFulW9ZLzI2ALDKdX'
    b'tB+glDTl/BAqFZ288gFDEU9C5PKTOMeTgSKmnaReAsHaKQR55BJ1qy2KbTOOLbNjZVR2DmA+GG7MLDsBXizT5hbgYQn4+of73PLZ'
    b'7zuQCIpVJ+i+dM6eooQXFQpGcKZjefkS6UHBouaVgcYE/rHEegiCKWjinRgyHIA5gJF4+JVWPAdodyDkURmPFlLsESk3R1K5aIOc'
    b'WHNrvok/ge+L4NaS7bc7hquSAD1ftHOIRAQbFxu+kgrUi85n+UoASVi8nmEOxR5RnFaWTEl0vfjH3bE/gRwYngBMYn6LmEX/hSa8'
    b'YL6WZIDTPcq2aBhFmtQgAhCImwY7g7xi2DijywC8hd8YI3W2X6e2KP+gz70jO2N+TmcCLyrmrhUYM1SSzDigvmxepvk7LoGu7idE'
    b'Vpc2bvvhNmN3Hlg92v/Au9OsYxZVWhZxlY6ANJicOflH1LSQeinp/fI+QxdCTxIWDithZ3nk9h59OriC6h5hYH6wmDoG8DNqMWXL'
    b'zbRS2b1dt3VY4py80mns/+f3f7/lwFkuhLwl13drkIghKUaKYTFW5oktf5WHnOl0ET9hP6paqWJE4Iqlb1PRHVelNkPovqNPX0+O'
    b'tFmy88jT2GUxHEjPn9VkFuf3Z5kwpktgdWlg0w5t92OhQYHaHlYdjYu0fe013I8T7aLAwEFnvddxJnOoymn7/PotTVP+4CleLlQJ'
    b'neh3sKsbZg3eA3/qSsSA72NzshrmVdcrXAwlgETJ3tgf2JEnjxlSnC1wSTeFWB4YFJvi0BOZZlF7QGYOHj2rC7/FXbMH0Xj+0JJ/'
    b'NXoPXXPm4Nz8GgK8qMiXmc9QKxyUntPvBLzuS08l9XBg2iNV1GP4J5Pp91zjKdJ9wSj6n+Bs5Fg1qh/unRvh1G2JR8Y81woIORph'
    b'RzJXuBVRhhoQldaKqe/5/IpokgKOax5F0PZG/1WeOxj2blf5p81yUCBH+0WZVlwNpdjfRrWzpelQcSEj5PyLHD1mHHRUCkZYt3B/'
    b'iJkeEgb23NW4y0MS9KjI5hTGqpQuHiJwVn/22MMBPS1+oAfkrbjv20WNV5OiBBPAsAU7rwkx3gOHl/Hhd9mZ0o7v6FLedYwNUgPi'
    b'lvDp4+gizNhjzlP//O+p0MDe1+mLHGSQpDtNmkC4n5oD6clwzOVVqVpwE/2FB2xj6m8OjKM1OETvLAPpMPSd/Lvootz6CqQ6k+OW'
    b'Fj3ETTNNgvptovjnurcMRM/iUHD8E6hdiNd6dguEBclyWR9TcWFYaE4aVbdKVxOczjGVDBzaqA0AIXm0mCCsgG/7DrZqGH60ForZ'
    b'Iv6GyA3kzImWlL1ZT4ssSf++ALYjRIDA2PKk/hywjoAbATAexEIUXG/EDaBte++WZghUhExTVxonjQJl8wY6oA7Nvc38asobBG8k'
    b'+++NOwgQj+NvkGEoyXf/IFHdN6GzZgY555FgAdMMWJYwH4f9rkKeTGYgfM72ncwpwSfHaDX9etgT7BE8pvcb0i1Nrxtk+qPRf3P5'
    b'e/R2EFBjN5VxMv/Gn7DMsczDDx8Lqle36XvxgZvabfSFqidJpOgZBicd2AsbN3fMFVTc1M3IM+DLfwh+HY+00WbKp6EGNJF9CANS'
    b'FPOh/HV3khkQM7bTNQCf/fmFVf72T5CA/+NvoCT+5xeIXVfQ0f7NM4B4Sw4nHmanTXGLDw7PxSlnmYf9e0R/flOldiHgtjmwKbXD'
    b'f9wmn2wjaUDYyNP/gBrPP4MatwrDf2i/rW/oUb1e5C19HC4iwbu321b/MtKExa/5FvWOHGoolCTLSnbVr/0+ioRoDaZ35YyEIrgF'
    b'CyTHxHDwWIFX87vEdnf4NSDKB1y5CssGxzpA69rsUK2ncPJ7Yb6gFhcCm5wWW0BOGiD4vr7l/oYv48OTpdZxaef6KedIGD1E/EkJ'
    b'Jf2A0NzGz6ZGcGj8+FFH2k0VX6jrVYIBgh6V6Jxw+3l/rzOrr36vgRPR0ZrQv9t9dPcvBUVYlvtQK1LSwKntr1Ise/HNPBjwAXuJ'
    b'SntP/hNxskI7bT5idI1MB3F56B6IAZxjXFYzEBdTHzISOUdYY/xbPBXCa5OInu/zq4L5q8TXPv0zpcEax2kbehIsk7f9FL0oiHDt'
    b'GsLI7LCu+htn0qPlSIyYFvpkb9pQMnYhBpzjCjBHR6jK/RMlX4eSyd4cfUEwSHkZgT3RxoV1EBLZY7gyrexfXhQHWht9OMrdWxth'
    b'D+Ugh/g3HslZtjTHCDtREQW6v6Fx+r0ubg4CmvjspTbEPwSJbRYCWR2FhuEIvjZfMW0sSqnpvET1TlRPNR2gVTySmHzBZpCnd08p'
    b'y98vzPXHD1DcBKypkXkAMQgrSfFi+gpAJEb7bGDAtLiQtfiryLMbrEzGpheTevfYlf3KO9ksMW5cQEGAEVD8XGuhZX5iGUOU8jZu'
    b'aJdioCmE/wnZchplVApmJiRamO5m2yZkiVFht75Oiz0wlPDDdkRR9H2QXvkVwD3mFgqzSeBenXizR0MuxjxIxGPEw8RARFNbAraV'
    b'K5QuaZt3PwHH7aQ1/k+PAfP76wzPTf5dEino7teQKtecH5hBd5T3XH/8SDX7L/1CmwlkJUNOpKwcCyM41EV/9rozEZeOkw2aNP1E'
    b'sWnFm7ilxjg11T4eME2aWSJormQ5/hJPCQpm+h+hVtucE8qkBGnde2wU924dNL4Jqmyl6jz5b7vZuaW0XaSibaJgQLAL9PNquz9B'
    b'sL8vfJLDlvX+SXK4HJ8qiymENbf1A4PDhBbF9Wv3kkT3PQWLGgl52U6NRhyYrY1BtIQt7EWIiDleRuKMLJGy8n/7ylx//AjBYiCK'
    b'tIA/4c0hnl/44DVp1Lak6DADm/kO9CMx+5zu/sm9ktIwynGZ2CCbNm8MXSsMTI37SR9tl1Btru6+yHIUKO4dITpPfkNjx6eovDtk'
    b'7CeC1alTKTF/JltBcWd5jG5nIGgWmjLjWsLSyPn9Xy/wQ2xKwbfdTAweM5FryoDsst5nw9XD1SEBcyGuomiy1I1LGtmnmgWrp2ue'
    b'sxproubzfolmjAQXpJHiWMuNORM0kZzNNkDjZWjdL47VlVIFgiU7Xob3+ftBVFajUovZ5srJ5YSYCEXIryPQd6g2KeGLhAiahTUF'
    b'34TbxxU0+pfJdhM5sxR8e+8A4KnLkzKiwpAEfbJsYDANLCCF450he0FjO0JPCOeqaRsJqb2x294E1B/B5ekl4ZKpgslTk1NBWYSV'
    b'BXX6ZDtlIUYeDRidpzYUsDNQhs3EK+AitCnR7RULARjP0Opz5gkoQzueePiEkg6aa2a1f7D0nKnahOM1/LNzU/YFXEupbvJFQwA7'
    b'su5YXwLmOZThO8X2aGeApX6NERvq1aNHYV0HFhJWfs6RcRwfM5FGwtNLLiokAhYiTMwtQ74TDRh3lw0LcURWldoG+jx4XswQekKA'
    b'bDPeMeebAfOElyXfDg+VF4VVtOWqh8qfL3wWG+YKWkURbT5SAYC90Xt10V1qKvxObcYGzYQ1aategbBcbzESuVJq2Xw0I6ybcxKf'
    b'PrbcfnV+vzLXHz/C6G6DRf/qkbeQttoyYYmqw1TIx/22YSwUcdcNWBgmHQxAS4vwx4Qf18MRNwf4RgUq/RkcARTn29bsfAHUr5hU'
    b'cVgPC0dXveKFqS/d01Cp5iir63Bd9YGPzyijGuJi4EcJ4xFgu/4JXCF8AY6kSz9UwTJwcIUfuUx7WsNYFHiKRZH3ftgaHavnOLS4'
    b'hV1TrFcBDLqurdTu0O+3ai4YxM9nK7BjEbrYQ71WZMUeFIjbpgiO1/XzE02TxYQ04i5WlqaafPUf2VvcS1MLG5Vg+PtulMBO/1VW'
    b'p29LwEYnlUybd4FWRNBGux2GyP0UWHXn3LCheEFcHlFWzM6AvJkMrcyK8KJkhRfKl2CJmqPItHbDN7WXnWivxdoNcdLpt01i2d23'
    b'IqpLMI/erZXQXvn5wud6ea3Lw0kFMIx78PIusV01gQBuG1CVOp2X95faOhr/kPPCjWO5eKPm2WBrQ28NSh42Gi/2pVwA9j2stUv7'
    b'9nZ/fIX79/tDm1k6SytkJ7ZWltfdtW4Inu8xCmr8oQnebdrB059iny6gAY7QW9Krfr1ASLKYJ8Hrx96T/FQ43j1QVp3fpA2h3Hla'
    b'qmohWoTSTo5HQJMX5lc5H8ER4FXnVhrLcgwCYB9mIcgNxB4BhTkrK7YMMd5vCNjgd3lnsrqGqKQbAJvnKCZZhqTsJFUh3YQ7MBbx'
    b'oLYLhhrVE//MV3vbawAuw4GuJ1UcwJY4bA+rONYmbt9ICwTUoLcEcTUJR3v3IQoAa5Ke6N2BfkA9AeBDGdi3Ml3+NO/CXsfUas0N'
    b'qOH4gBORLrF1d48NKrJeI4Vw0FPdLnyCnynEoTtuZDD+8q0+yJDgGmeh2+qZSbEAiDbW5V2wie7wDv5lYRebFNgXkNWOe8mzR0E1'
    b'3G6FGS1LtPFnl2WW2O+gCj6T4RMLOf67uCU304FqUrEvrf/FaBU8Scrc/nfuc7rFjI5QFrfeZ3AMINAVu/bbY9c1/dEQQfJ/8S7/'
    b'+AJ58PvCtygZbrbGVoiw6+U2dSAVjQoJOExLbUZ355+XbtA7sStO/mc3jyj6r3ZRWHmhbHfNNUgtF1xeRa4jcuusLgPQROKFOPcj'
    b'Qfuf/jZsuH6+jR8rN9j2SlZ8oWIsX8F7JPFw9md1vdEw91GtzK0BVVEPpFd1fsFjPZBM/+6oiIfPISkenWo1uERuCvvikgu8pUpd'
    b'tIz9zlgWmQ58cHoszRjKDG+iGHahj0HPYfuaq6GSDFudxIwdvTAzd3956P/7s41//Wx//GRlpZ+frBP1x4df7c8Pz2f7Pop9tJ/P'
    b'+hNuu/TpduydISlgvqWPhVjOLbZxmCp7ZjegJSNLVswGxD+id1aTXn0PGg/Lbe0ixgBMYYrheN/5vdhKGjgUb0Bw7t20lF+8lq9V'
    b'SOK80A8LBe13n65pUcRCy9t+nU3gEu32ZPMzXXGVM84TxmTF8odGOnQs07QAX5x6kZB+Ygd1lm02+jMx6WZY051OqfdS4Nq4eaze'
    b'S2cTWMN2+sWMV6p7oO2Y3B8UAke8k56OFO83gwCKQ10ICreO8/h0gWF2pCxeMaP//x2kbdL00iHrf+/Q0HtA6kNanfr8E2dzqWVW'
    b'N9z94783o/NymTtbcYBZ+kElrzlCRYLT8S/+j0oM7fiiH5OBYSI5TKZBKtTY7s/LmDelfQZb9LCN18b+9wtayv9+AVNL1qL1D5r5'
    b'fzYI9/NfEsvn+I9iuRLXK7H0IFEkgbHnzxGWNXopttUUq6oe7Y59+wfaH0KwAfs4jnTh7zrYamCtv/2N3f78G1wgBJpqgNOIaj9f'
    b'+M9kg/I/Nxuwl/9PZYMpK9vNysn6+f/C9IAS6Louwi8gPmNXO2ZN+MYRhNkLkKcHo+69kJ0Uiy1hbNtKNhT5vNcl4A4gVdsmU0V0'
    b'mw5deHsCwFqK1nX62nJeaenfJGdogbXdJhJhP7T7wldioB5xt4mbdoDtIAptvg9ihvH/8fnwZpmDiNb9UV8Z3i8zdMXges4byDvR'
    b'J10Q2/pGjJvvyB0Lpx9cQ7ReNMbT3eGalCsWPE39d8d5osxE5xwhQQz6bq7P2rptw/XRjeDGXhzduiXTsyCjallJK7jGqJa3eNsI'
    b'9lQXr730YrW7SfYkq7IgvdPkL7TcxBDe1m0LjCIOI3X870hD/7eb+E91EwZf4GWinHD+c93FOn/rLtof3QXf+b+iu/ivykj/g7sL'
    b'xb//qfnk/vd1F2hd32toZ1Exr6ybtieQNQTlt/aiIWmR3PmNSPr1hmJQU3YFO7TJ8X4/Zot3pXrJoiszCPzojXCMtxRo5NM2TM8o'
    b'xo4wXGCVkI/WGtFhLCH8iw2JitAIe4cRcUeCgNm9/TEbX2gaqNCHaVav73ZX1+IhguA4scJdEdcBKvr22WP9fEFHtKAuX5K6Anp2'
    b'ummFDmwnI/bY/YNOKMN3lPUvEcZLn8nVRHPdxfE0RkLm1VX3DVUCt87o1VOQMaA5dhflJif7lWhfuiaUth7Wk6UCMJtiQehoVhB9'
    b'+nuiGO4kBdGW0bX1E8hgv2MkkWCLhPBb2Quem3rwJI7mAgNanv9+4cX1bfaUX9CWv7IjPeBnMzm3TywLL2zCrhLfQV/1FLzw4sfx'
    b'JgG0z5s74N8vyAkb/15WAee/O78wI+byo2eOY4YLRMtDt2HSaMNAbdp7AFmLZGcpclaK7sPkA0ByA7eHrokYm/FLQ2cCk517blAD'
    b'78rsT2qh2e+Bzgsh2xaVxHJccwxzyWKbSsPUO+gjwNf6Ah5mIjPkgbPbl8a+vgsNpmVEhMMs+br38DGuieOt4bOIi2IXpvTfP9Vv'
    b'jy8sVNqPgPHHF6BAgPQziXIwA2A5p5O35vfHmR1qKW7IB+7slWjD1WVxO16RyRihu4uEPjLrVHvZDO6ZYXTbmetDYiS8z00yfkfy'
    b'+dVrO8KAiDKudKRXlN/wz5tHTjcPNzYsrMCsOatTMgfmWcLV5TUVK/nwhL9N8gCtxUdq8qQt5xN/Z5uGi73JTXL7eSfHqNT8XOpl'
    b'9oP3h+/wzobzQYCyg16zqwjpRDoGNm3nsoiGGOg7uHI18nYB+g2uoluk6qbtKsW6lbqs2E0KMBweBBTESFnMka5CF0dGl5uXOmCT'
    b'x2GJcqjClj78sx+Y5zj6HdQh/Acwz/ea9cfzP8TDBMYCT05WWsMjX+cXXAZdUCjFe8rmSJ25GIJACM3ZR+MNFZONMua+3hBGvKuv'
    b'eEMM3iAyl/7lDhii2/3w4IK8aPvukf0N+RMBkJon1RBRd/Qilm0/czzbWYOWbcsi9QS1//KSC7PZ8vi6cDCfFewYtL+et+gFPnb4'
    b'hMpAnwBQN/Y+qMzbs2hASHc4vZNaF2DQcOkRsAvUe2zFI+n9fOG7pNdRSO1iHWWf+8URtPynq2od2aDUtW3FNmDwaq+Sv8ZgOeXD'
    b'S340vLKXG0qIIP75UYglSLKiHejP9/0WIA/tSF4RUylm3C9aPmsMD+/5YyUGS6GumNECBsJIxWDZ86+D0IzVK1WKKPgPvebKvoCD'
    b'FOq/BhLGwfuS/7zLLUKJVmlg+kmTIAvoB/23SUhcb0SpnljE1uVmz10mWC0TtFy2kYIJ221R45HCzyEYXgph+bb++C+BaJf5JhF6'
    b'J5WAE9mNeXRNJ1FhWM7aLlW2ZQiGoZnx0f+sPezCYfmBLLNJ1lF7oCgGq6Z67QH6fvrlMC+ad3WGqUQ6cO/nC11OZzRWn+6tao/l'
    b'tcfABHOZ2b14eLzabsU8tcdFcDh2+B2z5gLbY8dt/fMLVntIM41V9H977UHN74nlFcAmhveeCN2VA6ol0vR+hskPvx4CaVMT3lnu'
    b'W9zMxgfJjCMMmT6uhkQTBQ+r2av6ERyKzfWj6j6jprDdCLCavuCFAmTIOugxEtiu23CxVb5daNQXd6p+V2HJyeH1RSMTL6L+ZThE'
    b'EPs+qtMznc/JjIiupfmkRkbzlEazuq20rRgAgd4VUYDM/e6fbYo7Ok+QE1z5snNDEWQwZGSH7FeRuL8lRXm7zJgCyYHjY+kxaeIO'
    b'YTDOJjlj9vJDCEuue2XHoEG1v4apTFupE1+0qf40QEZglprsySF+0dol9SeavKxnXmWJebWQFsYeFzlhA/tw9fFFg1D0U9DVr6AD'
    b'fGjquaC63HxGJVyTY6nBPViDkOubzT/0Qd8lcLUZlXS9i1W3/KWRVhYxMZsodkALYJKHlgpH11Tb3kP5vuFnyL6MvoXXZA2fKyWj'
    b'V5V4Mc0BH9wqg4MzMZeSyNoOsC9/+8J79VStoMXn3w0A9/HCiAwAlz2GQ0g5v3ZXjbekt5qeaYlnAWau3+1v0QwQoGC5mOsrSaDs'
    b'vh97M9IAmUQ6J0NyEYDJ3QKgyr24g2xOnV+0GNuZvO/DTGZGroGn5qAPWwBN0pM0yvoYSRT621doouE124l+GWqMKaU5/SeGcsew'
    b'2p8VHxar/PTS/wPujBAqXjpMlCAMkTZMmh9bKct9KKiimH+MG+u1Ayj2s0baGpp1301d4yIltH5+aonj06YmUrxFeGqJ1+cPxwgW'
    b'VKFm88F5EVMdVKJpQql2aMj7r/Qz/ttHeRkOXOOuO6IESDnE9SzyIJhNBUhF0vzBIW7DOrT+fU6rD4xaALp/fAonhDEJQ6FFw4iu'
    b'b4heiRONmANieGmcICACROHlXgJVQ58JW8ZsI6k1aP5BprmnSWHEDjhquAVZWcjPMa41bZwmzZrvp1KQICoGZtQtngp+4OB4mivj'
    b'FE3DcYIuUfw3MQGL28KzNUCwZnu7VF+gR+O1LLcoZA4iye/uCvsgmiC102BaEEbUHuR/Z3QWLKbF83CPVkIsxYuylDlzUwYzKVo2'
    b'LnitFk5KAKwsXgzppwK2wmPwKxlWiUno6nAaj6N80V3B18kkXrt0lCDdmX/8X4egdkxYkdcjqznUAYxVxG4MThIw5Hg95JzLzMc8'
    b'aIri0Qtf01VM3+tB66AjtXri9fz8VL0edL9BF9pBZQyEBF7RCN/fD7UH7VukVZYDPd3FirX61LDH3w/LkB0SUVIO6WwS76v5giWD'
    b'QiR6vjVe0MBGZA6ncPKCXpGJS3jzBLQkfnRi6cIL4txtZNeWvw9MT7m044eA8r6xYs35j60L/I//w/ZviU70D5FK3eEaFuc5gbf5'
    b'M+KavLt/r3eDBGQgx6ZBJvFWVm8r9rJbWUFl85JnOcWfUdGkb745uduGtWAUwYqixzbzpX7fUHXQ1qB2Z8OGGI4kr0Z2l03ajc0L'
    b'oSMnKjxN7vnkg8F2dAfB68BSLkDVCmowc6pBV54dOD91zCyF0EOCyWJ3X1z/IteT+jkUoGcF8nFH/VNUdIa63IKIygqRIWnSUK6X'
    b'HUZ5O6ZDDrUKyOty7T8sDB1PuWQre2SmQonKIHiig99UsgJL3pjbXFtzIrsPg5RD7veRfgKgc3Eg/jt9E4fIbk4+AgdXeKbL8CFc'
    b'R5n6jeWWrYX9JlzG6dqoDAIk8QXfusW7Kmg0o28bM67WNfN0GYyCnuc7I85w03VDFX25efeSxTkl59ezMdl/X7Guj2DIn4ODWbFx'
    b'fjWMqFA1hMYQpHgf3p3VFy4E2CcnLAS2zzp5FdjsTn8l6Ku7nS8ZF3O80nwQgvwIAh8+3cMc6YW148+Y4TVJ6OolVebt7BZfzf7l'
    b'KJQGWY2sTEmQqUJPS3qNfNdliwhux88naBLmOVB0fID6ftMjw5Nmj5M30IEhUYMbS17l3JBFnNt/4GZRFDTb+ISPqPUsBC5apz0A'
    b'CN8gPg/o6c0pPZAeaZDe0beRGN8SaQ7o/vY3KKKPSKEW7XjCDcBteCG2v7hbUAnmxzq2t9CJnWgcmru5WMfowbnzIt0wyFeEce21'
    b'4Dg9mvFDeBHCMr9nbOaj9twb4Nq23Dlv/kXrgLSMPWdGC4g0TfQqrz/5359iyYZngmpanH/qC+Y/VhaJbwmR4boQPWK/1vnemiMK'
    b'VgzVF/dNC5/OUmifz7iS4m36N5n6AhMqdxbmbZjPj+OdVVHQWrEp+grDNoM+sDiYNijgUpdF33Cs1UHGspsT8lRNhuOtPor0pIYM'
    b'jEvEcl3tW4ykqBzOdKgs01EynxGczbsV4KTwDtEOj8f6SRqiWO97DmY+mPpAOYkKa2GcBYN7+9R8MxmznZlOOJ2gDFCzU2aWiBrW'
    b'jSOPSjhdlnuIq56h1PB+kmfG9gZph/DEeRny/dNzMu7A18QKNZmuVX6D62uU4RqEH+GY2lfdeGsv6iPEcmpq6cG7eDG5nH9BLvhY'
    b'HPG9Jqdfr4hftMazTc9yvcpzIsnYfCiLHGkzbAryGi9svmc9PPLQ5sCaH14NGzYJF6cSCYDJIuZCJiVKvB9omDTjFGLm8vMD9aIW'
    b'M5NrWgCazr0KBs9Wi8M4OFV9Cg/1UkTn/oyZDSHLILXDkQ3QHQM3E5EIai8Vuu0cx5DUDKPkFYXVYQeGuIbfhopJ/Qv+1oJfkXbL'
    b'gWMchZYGOK+BtH2xhJmQ8Zp2KIlFuApcttI/24HZfHHHVSQ2OiZgCu6+jUsgZQ8oz27WLAzRgmp8IwfwP8imxr+/iEbArd92n9Wo'
    b'SM6QhqpmMFJ502oNY53fn2KNifTFq4ttcW2onNH+nv42ZpU7pm3OiqxXJPxXcvv2LvtEBMbjF7h/PIX2TmPkC7X9upMOuZehyx6+'
    b'ryM4YUG3eh8j+xDoJNetdBATBhArQqG/DuRq4Tiapg+NCb/IRBNCrwMcMIuOk6mCFeEL8XPPrzBuNkr9p8LY//ifCuMXKv5dYdz1'
    b'r2Vb8T7xdE1PTE+YwBvrjDsOvwxBjOOXsGHwZaRu+Xkc2bl3j5+dfp4+uuebx1hCJjKhj/hixEQg0WQoETqh1cRT2tTcq0zD0MS0'
    b'kgDvQage3T8VvzeLdUiavkmgj7K7HXMa1hhkP4cOc1PXu/gHk7YZbZJIP9f13iVs0EA63RNiO69Phjq1d2QuMQO3m2p2aQB1LNwQ'
    b'K4rLC2QKlGkq8MNnRHfI9VGYuOCBdcmyn7+q++GiqnShb9nGRP+yWocr6eP3WzQzzqYVYcrzzmePGrhjKML4Z0UIXChzDpM8MoIc'
    b'fr3H9L9U8iJSJAXPKHmbtKzmt09ihgFK258DQQ7BNCJ3TACYGJj2lJT0Weqt6SpGR1uMhj9Fj+6yUka2UIcaNiGAcNWiBFgQNE9t'
    b'XwHbzQKK19bmMBSFatTDYsxQEZCpKdqWN2uv5O8Q82d2Ceh6TUfSqHCi8ytYwLQITS+6IT1joBPpJ10ZkpuMPAe0QyO/JlaC28CW'
    b'JHI31cIr2ztkVXvWtINNRveuHnVGpE6Pu3roETfNikb27EhHb1c15WxCwccSvMQzxSi5uliqJI5R+bj+YgFQDiykfVUkzT98S5Ej'
    b'rt7JvV6py944+nfsVo+ba5nhKOP6Nn+2hsO92qihkDX27fs4WCHZ/O29k82HcyVhUF7veRKVzZiFCw0cD6PJ6heasT7b0vKNDt9d'
    b'u2dGZ4bgfsVjwwL5+yyvapPYph/bQfNLMZeDWYouN4zngbKaQD5pRaFK41eQhC7Rpy0gqLtkR72J/efrIeQlHomCkcw7FdXx1dxG'
    b'KINhwdY4FB17pZDlaThesqg64bjy0i7Ylh9R/Ve7OrpBbr3Nt7IaBmBpdAM/UI4ft6l5OyRLJzb8hQM7OxVlVgXpl6S4Sy5lwwUo'
    b'hIDwSXjfjN66xszwhdUe6joN6mrT+sQUhXifGBgfOtjmF2JRjR23dWjQpkHQ3uOmaegd4SI6zQ+X98vqHK25+ZVNSE6EAC6l1+kW'
    b'Cv114YUCYmClPXOH2jtdVaVugeQwgHELFbYe0NuvCYeziHhZ70gDTv+NvDFyo9UdRemIWlHzbtpjVFakke0SqFy7AfjWPBDV9OEG'
    b'M43wYnXW+4jbXJ7et3k3g1mBdbPsPmgxQVP8LMt72bEsL/KttYHkq+YLbA+HbFyAMKYUxv052hJPb2Pkwu4WKrQxXSH+3f8e8kUs'
    b'wtEKW7mmLmjOWImixMCmiaHEjb7mYuRZzUHevPM6Qgw7bvXBlwQM4fFbTbPBPKAcf+uwmV9+ddR1MZx0bS6coQIbQ7Gxyx6JXZg6'
    b'Ctn4MBEC51bj1pLFp79Sai0MBF4lfCO3vJOFMMUtJ2UQTipQsBkWcChvMcr4LHL9KwuQggQ+w0iRwUI3PQDld2HwrqloSwwZ3eiF'
    b'JLK/clr5Tq+k5h2UIC5OIN//Ra3VPdWZvq9hAyHIvSg0D4vTqJgyxa426XovGxFvayUpvtEDeNF3jJzAYI2BR28z9FOROyx71mbj'
    b'EfLT709QfpoDVyaXkqb4HsjDkzyj+CaTon7vzVKX21tdbktROIQshLfvJ4uMszlh3bXfOUEDebvhlgiKyUq/NdXh8YIaIqFlu3S1'
    b'rjKIJ2/svDs+0FjO9ogOC7DNCCgUctSLGVEU5GhnSJ2meUGOxDzW5lGiX/ZJL1cuW6cOIUMRdUcm8Aclv5drgoOmQva42itDrZ6/'
    b'7/MaKHX4Bs5okZAZxmzImibtcpguMUiIG9mFA6k2T7IWCSOMiuSRv7bfn6Igyimvd+ayoGBEy+A55jcA/1Fc7tEygXvqIUHGRgKr'
    b'MN+Nc/0qQzDsOyIwryJBre6lyntQVTVyS9OTl1Ux93R6AUUyWY5DGlgSNEWPY0uoM5DUwIV9ZT9L6V5NqVUNFJsepPZyszNQ/3fd'
    b'd212wMOtHyNZGWR3tzGGVNi9XWDgCsTd/DRp6AYDrOlGOsha07FMV+mlSlwmUraLbXtgcLzid61hQs6Knxt5rtdR157GsN9PsQyH'
    b'zlT3xp/dcZMaqTus87QRNES+J/6OlAzxJb++nmWsg1IZ9WVN8zBGNhs9nHgF6NpclYcBZpmAA4or5nQNtmjacW/0cpD0+y709kjK'
    b'4r8AxopWeKGvzAwBTzpnH/58269L7f92fVOv0wbgAnW/6cA1J3qvtlO0PmpRrlbLbzgToz3m72chse1qf0euWxMP15ZtDi2+FEf6'
    b'/RwDO0ByExFh9oMZKnGkZBGDWjTGR1GUovmDuWLNLtMa/dxnY6qJZvye3/IUPLtzcW07B5RGXkkx25N8o7tbKMOBGaNZjZkEMqqr'
    b'bU9K5Di1QivEBukvGu5f1301ZFtBXl0jJCEXM3j0tVomNqk8zhON6TwSeTRbCRIXzFIM7I9fOiItonM2dAZ8g3nWdAUoLt0RTGab'
    b'+ojQ8LeGhTDFTT8yYhn3G0NME3X9pzEE+wClQD2yvu3EUuE0XETqvDmHoOQ0xh1zCGAFx9aVGjxovXxR+okjgaLSUdzwgoaa9GUF'
    b'G+UyeEDdH3bDV8ayZ5AgVRQwW1wId1W50kkDsWA1EG0KTh22YdLY4fVvWOTuk43de0Io3PcEPXWk+dWMREClZX3vNga5r0426Frz'
    b'l/1+Oe7daFHXvuA1IMbaSkQC2Btbpb1OXmbihvgB6RIJolhA5xhDLFT7ga6H/r8WM8vQBBQu7zu8ILZ/zLq1vkAjHgWd6o4lkFFA'
    b'SjhEnHTHnsH75fXX++VRlQrIeENcznAOdOgEouG+DFy6o/kpjJNEOQCbHc3QyY0y/o/vj0PKWNAOp99kbIzBv44wA0RhC+BZLjoY'
    b'2UqlNtpHiLOa/WYqZK2AxJnDGGjJS5MKrZsPMI55pwPd5JHF6LvWy1eDJgFa+PCZG98B2PLMcYc2BUZZqrQoMGlamfVngamx1TvH'
    b'adMARApPx280Utwvc6PQ1p34NvElr6XHa2goqF2DlE+hBsDabL9RHbVIlC3jPSDPzereRGo1KQHWoY1JFJZjOCZc1cnP97dFHtCL'
    b'QA4zjq/GX/nmStoLlp21ha75DOVbAeplJhe1/RHOz2Or0tp78Xh/5Tzuj0+taS0Ub7qK9W3hXl3qw8/F5rpaGKXyJl0fWyxSaoMJ'
    b'L5ZDSDzvD18LgeNDTI/kuURHcT4EDpOgFYX2zzdUUSBr8Tli4/C+60unsWPVQXx/n4ZzJOKaRT/5w5dyqDgwimstRz9UfIgWt5V+'
    b'g4icMr7Ik4g/Vj3G+1MZzXKTrUOU0diqocld/8VXeVmM5v1egCKGk0BSj4G1mz8eqVcwtcq9AItkSbdl0QvqarZm81Pd7ZcFsXDv'
    b'8fjYlWuWeCLk/v4UhVyUy5ur5xfJoKGNUU9ubQZrofdZPSyDjKAQiPV4McHz5SxWUDjkaGJYLPnpQF+Ybz0xNVAp8IA7ialBxPp9'
    b'spWbBB7mO+87GhUULbHZS9o4ZLLlo0fK3hdeTtV6PABNFCwHO0PPwKh5wWczT3bzoUM5ve7xq+B6/rECW3J/+3cZuB53EBPWrTmD'
    b'mjAN3GK3HmBLaHsV9IRn4IGc1M/oX6KT3W0NLANXrOWu7UWa20sd5/4obr9277Ilj8n/Isof16EnciNDj0bsiAu1Cyg9NyA7Yl6G'
    b'3QX5t2rrnZBDxv6Lv08fF/n3RT0SYQmM/Qut9FE2AK800GLhOkCYqA6iFEp3jq8HiNdX55UIOy8pbGwb3TxdWiPMJRzA86L4Eeea'
    b'r37pt4n9FxaMr1Z6h0HK4zludUtdmeShpx/S2eywX5NkSrGvxkRX60a5jKWQPVOBNvRZR4nFKdqGe7hYNnBQZBUpFCOoM7guxc3Q'
    b'l564zYg1ysWZe5vBkUbhl81Nd6tF7FBYnRWfhAOC5i+UEi0qiw92SrbcBG14sJifJResY7WVWxvpP8MqTEIZYpLIsCX2kO4TivXy'
    b'1yeXp4YBRsJvAJ0FbeT1HlRT82e/xzH3wbsck3FTc4CklNz3hNRcokwaTPis0qJIwjqUHvqHDL4tHUMNZWR2As2MriKxKjYXC6TV'
    b'dkInyW6wfeuefdD4YSSfU72CByK68bFcw+TyPSDDGmtmx0S/M/CNGycXS/Mv0iiXjg+ERs3SqZZXWJmGpF4og8QBKPH6LBff6fdS'
    b'Rna2lNXbNfm4dew+lDoiWOLQRn9zo6tFUug95pU4f8TXoGjEnSPOAd+6ue9Azx57pG+Yi/ol3h45VkDT8bV8WeKy56kkmOVzIJl1'
    b'FVNL1z6j4GnfTOuShoW5BmSebwRf020Yod1qHDtPdwcGZf/ByaN1OOeMluRdwfdob+B3oUHC5r2Z/jZOUGvZPFR3DXjjjET38/1V'
    b'K0ju1dvx4vCKU93jkby14Yi92uPEPK0zcJCTayDigeKAN0jfy0V2pVEKSzj8tF4ccrx/H5qXQkCvSZD44zfRyA2gCJaSPzjt7n6G'
    b'De4omOMRqHBQor7KIq+Astg7xpmve6bgX7GhGwyz4UYuj1ck7w1AaMdFYHFEr7qz/X8lMx7Ojjyn29dcd9hCWDu88i6L/Ss/6BtJ'
    b'rfteYu4oZCpywiSY5esLdNt5IYW7Ir9WF5Mu9cV0+hCzqtW0DYeTGe8Hzg9rjp7D7RekJ44B5eN5glfsPZHUzF2heddoMfh5m88V'
    b'zeDQ7rj7ftkYX1V1W9wL6McvktQREQ1b9DGwsYz5qI0C6k3jNyY7yxbuQwoFYgQNcfr+GFk7n4Q1YpOsgd2Njajzte0toQsW3HLm'
    b't5IOyEGymwvEA8CvqHT2cCA14dcNoNeQVCT7n+9qa1Q6yXFy/gLODKB/s76XGwV/FFWaZGywfkHEN1/Cq0FloNOjnn6/+WuVMDeK'
    b'mRtRVkZBQVRgDkRzeMIGU1xrMvyMIRytAACp0nMCI9Xw4xJV79qA+EA2tuSg+vu034zZOdiShBCbz+MPS7e6vV3HWg6w+/TGuf8l'
    b'IMYmMSUgCm2WAv8yc33F5GfsxATKpfhl4NtjjPn7U6yLg/NS7OzYCucitjx2dCzMkOgt/K/Iv1ULX0/q2MTqyGbFRb4ZWErewAyi'
    b'gVrQZI4GZmODdnw2Y2A1juj1y6Q9gMBrJmEhQy6EfZdNpww2dcW5KnHsmZhq6BjLvbMEbzR7O1sLTAxvhxUPQqxfoKpsqH4K7jZc'
    b'6raA2rZ8zNEb72neblwgLgW4/n2D4IGZULBjFghetP9PNtwTQ3hMFcw/ijnnFqti7R4oz3c33wuli/tZEuDy5fbOujQ/P5UXuFn7'
    b'j1OjAgMjsDETOj2rZppB6uxY3WBihJLyzbhUcW7p9ZtR4ia4SqpdyKhbNu3H4XMiETC3Ln6N9AjkArZ9KmkSbMz+zepXo//LFSp2'
    b'4Hgn6Ca/ELj8JaGMTYJZrWZThH4wigr3mzu/O+ZyNUBTqFktHbGj7CxfAnPYcfsY1mAwScOUtDn4Q9cKB9AW1mRKP5u4hSxxbG5e'
    b'g3J297Cua4Vb59CkL7YDPz/GBgGHn3Lu/V5LRUw4qMBNvfE7zjvSO6UtPkABLRR4i4581wCOSh+OheCMNvXCYOPOJkz0/X/5OTXB'
    b'OC+5ViHCl98sSMYvYO/cDICKRL7+Z+fJ4sPcDYTXnaAPl03oeK3okmwBf/21XjZrr3YzECFXDTuU94jckx7XbiarKwxhJR8Ef3ci'
    b'tf51s+qI/rGbfW2PXU040d0prUNwO4zofZC7UCobY1pTpEHPy8p1J5AKQZr38Y4tqhVLmyiz3okIWoWOB2vIjJw/35NXfPARKeYa'
    b'YZMd9Coit5dpqtQbwE22O7wrU+3PWQ8uQtMdf7QP2swN/ECTm/Cinm6O59Nh1Bh6i6HYK7x5sKG1NgUz49mH6DuQD6brVMc56hU4'
    b'VCa4702P7k+SLdOEp297r8UdXyDKPPMfajeH5XB9aK5fCPA9cTUSPjXWi0kfjW2ySi22HNJt+fmmMUp839N7eBDFUJHldJnz2ytk'
    b'dxnrZ1q70ueHUgog4rsyzjCvGiPL0O9ELTWYoqtC96uA8fHLhw47UpM2sC849dMdszW+SKzw1zzQQMyFXGYxQXrWoBi38zbXdtJx'
    b'VsF8pY1E8kE7oa3M6WulZxrLXCkU+sctNZuHn2+vw4f8tEO9mb0CekDdPCHmuGaji3YTcMZyIH2I0bTHpOHek23zy7e19ZSpIQKC'
    b'VI8lxJ+f2ZGyWnSNX9kJ640x5H7hcKwR2mFbYg9xQY+YB3uEwedrOIo1qeoJ3hk6+PzlPh33Z/mOjVwJsh1G/jCUpWAM4a4bh+zn'
    b'R6irfVnpdVz95G6PUwmYIy/wy7K4M3s9r40hujNeWspvEkrFykfKMOTdlhHgFYgBHWpDHMEqPYp5Pz9HWRAj/RFV5JQf6Frrc3fj'
    b'ufbIoE0h0E0thWJ7ZV9nrBJrvBe3EdZwp8ZXsMmp8q7fkcWYni7fOcSlzQXhQevgoWO+dgI6QDq1eRAJHWfObmrDNsI4tBEjAumA'
    b'KIfmU81zDL4W17wVgfRqMo0QXNY01OzHfXKZawhryRwqj/vPx1CAUMPxQlyUnEjTSLhjRrBV8YI7VKDFTUisBiyVZAl+DGh0NgLS'
    b'E3kBb2T7RQ84wxwMygCOVr7BoEwFaoe0xYrm+UBAeaHmBLxfDkTY+8WYgtVvq+4+J7YLRSsw7HiFr6q/4mKNqIF0VLdXSbJRWwhi'
    b'fgovvNTio90ND7P0Gp2ExCbqCJBsLaB9wqyQPQfqc+SHk3sOih4akhkvCcmZETP6329oeCIqtNGiuIFxjD9SbwEnAv1OsVJyRsRy'
    b'GffmFgyXwnCX5Haz5HyRFxZKciCnwl53ORXassL2oPtJMdDmhYHtCVTcopc+oQaun5lPCTQ8xPzuSZs6gefqEnoMwReI2fDoZKUF'
    b'h6YlFeI1s1Jnvi3a3Abxc9xpIkeqDYWJi5rh5/vrwb32FmmGFqCqInJGAmFRhJHgtmvPagl5dMQ8/7MQwQxyrfN1U1hyXGG80sIE'
    b'Rt1yoiPaO30DynUHsyV7OfZia9yfEc+yTCfPb0mGWE0ABQMPyiDQ0mAA7PLqigU34KtEQzGugMrfoq/ZqFq/m7d2EkZAIr7LWBK/'
    b'MXkS0yeXs/3xQ9TntKWCMuP3BP/QsqsBkLtptWf2paLvS94oJpkIY/Xqg/0iGzuMTWMSgEQ6i4/3dHNCwzrqstnJGMAU7ibyR8ri'
    b'7xvfPbOgxlIKO1OLTmqD8pP8oUTUkddsPvUH+QdTVE+Z/S7YyenbXai+JmnGuQQLMM2j/GqU0OQ2l6sZBtzLgHnNFE2Pim/LvueP'
    b'7009lt9cmXK9SsNdT9h4vl9jBnRQtu2INt5o9hu0ZB8wqwyD6bG9Saxk+o5QUKqgiPbldsZNQr9s603YTc/uiPR/XLOaqFdCSGAL'
    b'cYSqoSl+/Kvfxt3ORJvoDE5bLYdTNMpQTj4DTNbWTkEJtFg2w7qIPeYYM9xlGRYOQxQc9louhYgW6I4FlhQr487CczoLFf2+Y97F'
    b'nz6BO3p3dUjLmCX00nCQRC32Tyh7R1O4kD0efmhjnmTAgGzeoV0iTikTo2HaVRr0IraIveYKhl+VfuZ0f+DB2A5i8Uyxm/9GCaQ+'
    b'pmMvp1gM5nnE3B0c5zbkE88FyApTb1M+ahK8HSZtBJAICwMbkNeqwhjrR0PPvmv07i3+O9at9AMkaAjIEKebCf2eLu9SxdyCI9ha'
    b'TxYR5c3Y/aQgy4uVwuSmNB6lJ3z2G0elqZEEnhQaREe/lrury8aUkr76LHFo6lYxSFyfKuQ8LkIsYSbDmMDTnFU6ASYkytYIymrN'
    b'oEfnVI4PoZt0xy+TxUBZMCEEzdp+eArVBd54i8yb4rWTvG4pbqQtIYPW3XfPO7l9sZCOmUaVKtIpa2URLUL5XHGSMYtmNZIqUUPc'
    b'rupKFM0cw9/7ry0w3IzR8aUbUYUBDWwaRa10bxoYylVngNOCIAp1HP0lLH/BoKhgQvxVCi707Giz3V02T77QZ7jdEh0LNbNJcyG+'
    b'2UF5NEegMvch+K+ZskKbLtOhAZK5gswJq2hE7NiwX1bzOoYsw2BthzyZUaJdmfkdPwgiVrVTDPOOpett6mgDKgWURf+wcBN9f0cY'
    b'6NSLM448KGXoyzfPxx8K2Xw2SpLD1jmkqCRwiQPm3/cHw0hcUIDpQIpL/0EKZLUcu6/Klvol4lQB4CMi4OiwKOEoUabd56R8LVfs'
    b'yoYua29agEv9Gy+Z49iYqAT2GG7iCyb9V9HWhkxKNWvJn8TbHVm2HTNl0RRvQ+6te2R0uFuCxgFxer/gYVQ5ggqHYuQOzUNFZUak'
    b'GHrEtKYLsy0tHP/Q58ohrM2YbBMLOuXA8V8CaHIDfPwTbI3hKQHxUijxTWYRLhFrUndVEbwW2le9yc05Zr7tKt30TnSs7JXz9zq8'
    b'PYnLBgSiCvUIZNMiISd029SJQuijrZoQ+f4n2qqyyz/jRXuJA45VcSk+lZJLTT39ZHIEDmyARFGi3ofAHSNhCUBfS4/TNREb2NVX'
    b'ZhUpyveiUL0NVa0/voNeE0pjDABH/LpbWLQ2E3r2XkEVTFJf2F1TSQZi5WRWC3j0FrbfCdx/oVL9ykpUF+P3AddvWin6/FMWeDkq'
    b'3k24fxeP4zcCrI4fQwjI0L8hDOljQ5IQ0W2OrFfUhANa3y1zDG7S01YW9hs1BIk+Yy20n2xdjl+bGFmOBiOBIZbVsrNZkypyfYmU'
    b'WdbKUvsFODQHa1hgMnNFBsQdMDVgevcfrd4897OwrglbNOZLiILbIEP6Use8TQm5bP7pqUNd4FDD12+3+ErYl4X6+VkcQuay5Ysk'
    b'eKbWvw6glZLzgG/p0kz6gBh7r9a+eIP258uPITwCaA6LztTtHcpmgEbn/ZEJufFQkQ0C2+vnGuhGWM/yqScOG7dkW81QDpaKcxiJ'
    b'3uRjaqaPJb9wNz/TvZeV1GTjW3xJhGTc+yEq7/z3WEUWvaP+pMJ+e6AoL5ACU9yQcAPMRVtTKNshPLDb1z80pFoCIf/OqkiW7bQY'
    b'TkIFRVbazup79EjozZB38fQok8QVGAUgP+BFfOm4GKS1I1xD0Bnexz9H6MWvoa3XbbmIicv6cn6jg2M7HBRPkBfZhz72B82AYpdd'
    b'+hEs2Bc1VYlnM2manxgyOJRS8yxLR+ICsI8o38XdAc8WHfhi7TWNoiSaDJrTL6b9oVYLC/jFFD/m+J+/0GBj1Sn5QJ/HYqe+NFOa'
    b'QRusCMS/B3u8TWQGy0DX4UTAIE2rswFCr8IVGDrlxbIO3dO17NQhUiMka4VRlJvmNZyH3pHst+XF6agdtITT6UP0FYisdz+E4/EO'
    b'D5ANfOPjunuNod12M8Vf6VlpwTLpA3r3XoaKTsW1Sga2STyNxMttw5Vo4Z5rWPX6+m582bbQTW+GyzIALqU2zgSpYr4ZjZQInoi4'
    b'8zsB/A1xXZwEXtLu/rlFPgUhgA7OT7d3NHmaf4ka8/7BCsn1jg946+5s8Bf9Un0VnZEKDYyLVoPqTT40Vtvv+JQUpnzpgB7DCXsq'
    b'j7qGfJ/VCdPviRl18UofhbQmaMQIQXbAJUgW/09oAad0ZLheGMM1W+Hy5SkTOLtJABiBjgVXlg1zPz/ype/d9vBVbqYD+CJkSyVg'
    b'cFw0XmlC0IXymvcD3FvcAAO29JbdYAHaKOa89YYgr1yc/WNWIWibvb9fNX6ggEiUjF4i/jbR02qMMU2eEtxTqhODCaL1XF/q82BW'
    b'NaFmAaoneRAeYpNh7TIJ7GWHkNFkJTbYvTk4i2F86DQClv3THccO0ZS/UHo2vGaumjSVySa/9vmizPKjQhvnBffpM2wnI2UVqYVZ'
    b'IJVrMvyLHTiSAVaUfec/fRg+OjgGW6K3Ka0+QILty1KvidIFu4ypYrZxTITsuisxLMd9UAk+9nY6ZNZrehezi1y11kxO5HuiqAe2'
    b'GVfrcPmnl4+iAHf4Jt6s4QgrmZBjkh8Zu3ehBS1+5dWzstzxI8H+v1vOsw3hvu90qV6RABQSIq/7Gm6N8qor7MEC+fSqTWyZju/5'
    b'X66+R0ziUK2BOjFlBP5/3UP+r3vIv3cP6f8r3EPoJ/4L3UP+V5iFkFj/l5mFALQ0Tfd3dAr7NNdxR9uvLBPlnPoBBLUPAg/ffwWG'
    b'yqXzAbusWAkv9mrvYvUfV9BXQfvkG+bc+0TNhPhfnNqAikK6pYEyf5Ejl95coPEtVkBETX4fFwI4JnDUd8u+bUiM0Ql/eiKU/0gy'
    b'Hi+OhjTDyY//RT4fo5p9Hf4j4ERcPklC2UIr6rNyviTmYDsUni3ZawUKC9xFpzAs54v1B0HxOVMUBq3kC181wxwbx4E89f8mc40U'
    b'xIY1WM2oQg7wYHJtO6Q6B4GazK0vxVP9xU8S0zf5Yf+hlwYKNIbFNe8MKKcQr6Jvxahrzdr+7oETx/qAIIb/6h44SNLoK3axXjEA'
    b'knnZPu8KaPcOnq+3FhiuK8t645ZsMLdNSh0zZMDQskbky77HGX/+EwMIyyVylVBafFfJ+u88vK8dmMc5A5KZGfO9oltC8+t1Kq9g'
    b'GUnretXP+82cJs3084+/gELIwrQgJvdIzkHZ6O3HbfF1zC4RzmM33TddRoBbN4YD72AP0wzSHy85yKDLZ4IQ71szgULP17by75kh'
    b'UC3J62BUbW2PuwUTPbP3WdFNMrGRM/78J6LoYLiLn903okcI7T3UfGhHzje2YDTOzWG51Erul2nFS+vlx/mP1sNp8MB34dI1948w'
    b'oeHffzKNVsxww3URcQV+oW+ga/OjHt3/rUie//E/BZXXGFjYYKUoswFTXZuTsawpYWKPBIutvGq1xIADecTT/Wqxv2d3mMoC0IVa'
    b'DDw2BcN7jAPsnzfPjNeZovnBlR5g29cNfnhNiE4yojwr3wqLpzKSMgNNlJ+atgtQ5d7L3PeTe94I7K8eR7fKBWSNlBWegqQu375O'
    b'VJZZbtNbfDhA2WoeOs6FVKXLFvwlxttxDj59VlFkdW96yMg8B4fsUIcAR+eI7LjgW2hJZIz1WHQEUFd+ZyBP65//6Iw//5H2/C81'
    b'bGZ15ab++UAs2WGxzba7J4wqZRECgIq7E6fxVml9OQ1XK43ffzKtpEdh9aaCJt/GMZIFdKspPL/AuBjVulbrEQhuO2pPBhMFEq0H'
    b'ZfQuvbFYlCvvN4WVcn00D8NoGEWbRygs+G7VAeZkxRcx1nb+JIQJRLJcocEIlcTcachPDlpFzHZvN7xQl/V9IiEeGLWExIHOGdhq'
    b'9AtS8AViL+oqX3qfVChBfZQKMcVxHCoV9uBA1w/gbEXZX5E2G443QxwVVr6ltFerN0COXjsOCfa0sIt6UZOK9EZo//1jE1rA48wJ'
    b'/VU6qy9FsmWt6bDy8zfkzIFAUZgg/f73N5kteRuaqGbuoNYYRc/rS2lg1lCk0Jz3V0u71UJQn5eJLhlBYhrVgvvAwv7OfJuAbCGr'
    b'ucYMsNA//w3X4effCGlVugZxM4XwGkIJE5+BFOyBP35cUamJdf9yznUB874lzC5ufFBZ4DRRls4fJMPP9+B6CGKPSsHvOnK6shnY'
    b'L1TTHBrLlJpFg0mOCh5lSjAa5hShLn3wuhq/jl8X0j/iWscfIYU3nbutdRYdjRiDLYQgCKvvDtcZYbWheVDucYdQ2T4wQN2lpNDg'
    b'aNL+SRwxkpzTdOmFQkOI6F2REQCWSfkOMy8bYcTzAtovCSuogtPVWzhn7yN2369L7p0IHI5FWHF9z0CraoBvaDGm8vJm1N1s7oHk'
    b'2ET4E5WAv1H3fZumFV/FPaW7/Z0wnbt7y8P4lZX0jJv1DtUxVXyO8mtgXjdovLglzOq4gjlOV5d7H7dJOTrAt02aUeXYPlc+F6w0'
    b'T0hkwx1juJmBDb6hoNdBDUdJGhSHDWjgpcJIa7TvLd4l6RvLwNTnoaS9ZaQc1jsKr5A/3etrXPWkrVAj9rGlKAt9EWdUor+FzV+p'
    b'cX3Qi4Yubp2vJBpZU5WVWDpEb0cLOXPu072y0hhxn+BXHzgk1XUHX+of+LvsSDcQ9uCzOspJiAAWzdPaTOWfOhlrT2fKMKPAgby7'
    b'HcqW4zm8ltSjf4/sNutkdEg09aNl+EYati5jNgSa7t1v9xt8jxnku6kxL7dbf2e6mz7aEp72YD3evDTdrJgZKIUvhnSDZ2+uYg7M'
    b'b+rcg3YN5ubUOByq0Q6VwSorg9u9TCgSW8OQojsTd+ueLxRW3UhFFRWkfPBOPZno8ImBo8zYlkliFnBe8gguBlqnxW0Xe5XO6biG'
    b'S9Xtu8AVGExEuYssDvBXaysq3LwCsXv4UTOEJb4gLm6uW7/f48MeaseKQHKiZ5pOLPgm1GQOBFALRwMvCSpi7tNwiUpO9Pt0d2Zd'
    b'fLroc+57eM7vT8pCuf/7Qrn/+0L5PUvz0RwwNKexd+GIHHG+DC57hO2DPDRXzN4Zhy8bsyp0rPcx6dFmABU7sv9OFxmOeGwuQm+q'
    b'M7Rol+bzMzY4QsSWENzvokICVnOLCbwJt8M2OEIsyAQ49fMidDGSH7emeiVdvxwJdxCCgVu9x+qDGcOY3kF3Fu3lEgxiuDITxwfG'
    b'+fsdd5weiHcYJbpurPCir0Z/dfTYyRydCxGPcz7rQ7S9iuFMOBeoLMjgoodyKcUMoo7bxr2YzCCCKXWBnY0nkQtqk6dk3r0BnSEU'
    b'jPWqczNJQGZ1csRzBIYEgm2dNZevKv0VjEiz77nQ/hvHQJITxkTXWec90iG/v1Bt7yKCBgaNjJNdPegoQLBuaEZiIbQiOtlayavP'
    b'XGpryx79bJPY50vXJh3Me7uwTREjXS5YQK1Kcb96thFs+AB81CRnXewk60e/eykUz5Ubb/JI1geRJE8N9P1TFHJ/tbgoMdTqLrrG'
    b'u8UyEpBAzXcrnb7T8t1WPbvpb7KboYzQtakjjNgdR7xHuoAVBlclauymdWub6A/H7POKTDpsQisZUvgyUMnG17C8M2N7qwp8BLlC'
    b'Gx2JPLNL7hrHezS27aYaOLD97vRuFy/hha5u3Gn8qRbSjD4xRW6DEVuYarzHDc6EJxx3+srk3Z2iFPXRQUGF4/hRQEd2raBUUi6/'
    b'0MU03/ni5AVUAEHPrhQjESzqxJaEApDodPGo8bMBevhdx1kSCgQrilcYVYO6yZdq3eOhUgEsBqb+BdCFKDZB171+FGDwo6bk3hms'
    b'Vien1qXC+jZAe2vuyTXAvxRYom6GSaRHRwTIb4sLjVHs0bjK3/EG0IOegNFA2DxsdEXNVhp0q5AWIUcs6RoZyn9kIMCz9KeeGgwy'
    b'Y1tVidRPn2OTdgEINZscCTCDBdooHgMQNxI71fM/qaA3g18A8r/wA6o7eSsk0LdiIRqUypfkQDcYdIEiEYloYP8R1wcbMayTUqwE'
    b'pnqZ5tojxWGC4EG62C/6RPQVUf6EHZ2u/7xfgKaFbh/L9uiD1Z+B75IgQHrw0o4DX6lx7wG8lh6eULUbx0djk2gJmnhRIbvBZSSN'
    b'MUfztw056b3sMn5uNM/G8eSMfiVRtULEtiu3TJWRXxttw1YRUwTwqjZHFNy4zBubZ5SDYNvlSpz9+D7RnDZ0Y2Et1VREBf/5ElCI'
    b'cKBUJcFFY2jI6qG/0wKNOCK8eGooWc6vDUAEgm1xuBGyu4LoMSJ1076hRrz2l6oZJnZDJ0mX81WZ4j55acfNL4hsrpZ9MTMhLNhW'
    b'aNRAHanuwKFL3BAyfMcjuHuIL8E1TnNp8NXhyUYuapS86AQmpgWlklcKzo/n8dLku48pu4pgxjquB0IfLRM+pzoMPQ+8GsvqcQzo'
    b'g1lzWzrTrZ/E0z1KrtqYVeGc20NgemENj5zUrxnStfUik0iCm4fybcbf1xP5gCY57BwstWkTSYjI2u95wQ13Ipd0b+GXrzVaiICz'
    b'MmXW+yOschDh2UZ/QVazy7so5KwZf06qm+UD0m31hIrqEApHFaHSvM+Pzwc2b2eh/o52v27Cx/sEX/1hiqyaeM/txuujXUKo1REU'
    b'XFKsSqm6PuAHBJBzPw1V2YOYZbRi+HqlX3X5W2L4gASPVFGUZZNZwXE1Zfq6ZnLJuRt4T/Qdo2U7cor3IlWwvmJuQht+3JbHcQHq'
    b'gWisvIhmqeE+OYuJnvDzK8S+wNiaVI9pRMFG2wZeUcsFCPY18zOKLqgHL8cUz7NdenP2n9o3iRbWQ1kTVBPsmxrWF+8RIipy1yf0'
    b'j7PiKamY+g74/njIWIqlf1KR7xk8r1DQwV5lBulY3TYdqiHNeYuCvLz+MMhD0p+/pmfFTE+WUDWp7y+kthZwkEunANirufT7JKgs'
    b'pzVIflIc7R4ltQBsTsrAlw7nmnIz++LV3Cje/pVW9Gpbm7PAk0AOrFhdvWQ2Zj1pX0IQlGG3axRNVocJG0rxVupPylQbEbGXUDF1'
    b'4GxtNaYIPLO55ltXW/B1CeiZIyIlCEIMfPcLXxsJh1dWDXf1rlYmb9WmFWoVtGAMvdSyy5wA9Lw7VrhJEwORG0DHCqAenlhPBXd8'
    b'zuaurkwswZQGN8cIc/BhgE4JDZDkBnoSdDDPSQkKBDrN10aME7zGQwR7yP6MY3aDqlTlmXjwttnu043P4xAVLwgzmIXs6Xt4GR0z'
    b'2y4O0aPye9/xlU/Wd41iu8sDwFL1FSTXd1fQkR0/e/RY3cGAW4gvHYfDHEoTFzU3c5Xb3U+w/KUhg3UBr1hSQ2/rM+a8UBuXlGHt'
    b'XRsiv7Hq9HeNLEahdtXItKs4AAusZwp/kBn7O6v2y5mHO2+qmct0lbT+kSK2KQp01NHgIrj3p/SXihrTXfNtU+be7qqGIj8WEMk2'
    b'Sq4IXnWxqVZYKJFFWb+nAJkI8h3V15pKpK/PQjom8RJyJA3hpI6yBsPA6RRq7aaFaEs2TxOJk9ZmxHE4jNenk7vlQLPNjfr4cVjS'
    b'9xiGT+c4UNMxtLO1kQQAsBxx2zOOAza8StDNj8NCn0dEmA9O1Iq7Cb8fHz9PFFD4lN6bHCkBrOsWiIyMjzENNV5t0tl0Bj209b3M'
    b'VG/p+x4jZm8mfpeeudihoBa0z4YiQqcyUeS7yG6jG1bjLGBt/SKR0rxskmU3aP95QVtXo34Dnjy0VMn8sNrLmSfEZ/bJzuKGiYWU'
    b'ogVMvfwrcks6kW/NkryFlrFuB5hUEzwI67LgJnkCgEoQkFRL4qQR43SxRqnxoPTd/aUyWd8uTsA7vTQcrvekseu723HbsagxDpPe'
    b'LXNQUzEoDDQw/jk/5JnZnEqHOwIVmu8qZNPbgiYNTr6a/PcosgydhoTkTQ51hMMcmZakwOHGqtLbwmUyA9cI8b1NdJ+K+R8h/cRk'
    b'u9jiB8gz7Khm3CeFcrhWLJO2v9JaMHjvXp5XbVvPsqPMa2WcAPYuiErAvOAzJKxJTIluw2PerG6TMxv0/UtndeyXkpfLApvaI1Hd'
    b'2MwDSZ6x5lB6wYwhiIREI+zMui2W+tIMBXD1/pRUuwRm4h5LjZMiO8I6SgRCaAx/5+9ZHCavw986/d12NRzNfJmRKWLx3kHqeBPL'
    b'ixfx3KZ1Q00BJgJmfzs4/lO6gbcmQQnZBjdN7FCEjDIg3SgNauOGo/80t02RSfViuxdH+x6rmTzTo8aJdKx52RP+eWa7uMTPMZbl'
    b'OwvbttFmu8uptJB5sWy/AL7soZD7Bap1UXWmKfxOnLUTqf8SL6pJvSv109G+Xy58QbjXs5eeptXQyBSpayzG3qOCFOqY/yatgqNV'
    b'b4h4Thh8ZYbTMVO2JmuUMnM3RhEze5DnwaQzr6lZtL0A3HAiKiuxYzhhOetPzA/KdpaLM5IB4qKIINSIGkMCpG79xSGiMnzhavas'
    b'DXCf9nBqtQEchBdqRtYG75mOY0My1QYMAHCE/5AS25Yp+NEc59MOyXgxJtzdQeEc5xplAghazGK9JGSYWEzK4UWMAx64qEDclOoV'
    b'YfhrAZaSELtsWODdjwlaiD2MzKkK+GFinnQ7F5IkRA7qxMF4FQR7uZlVwsuh7z372KYXRsOFHiciB50ZOOV1Q7kDaBAKgEHPRfkV'
    b'gdCTaaHAYLqpLGTmBdMZ3KrbgfYO1+DVRhq5Y/OoFnCYz7zMAkmHov64o0uhVH3JcfPbKRB8ATnV4wzI6pziZfoZwKFwSmzczwBA'
    b'1NeWjhIZA3grAhIj6kOEDhm8mmgR+0QKoO3O3aoQXk1IJTY9gCC9CwL6szHsTiB+J6CS+ezN/yVuWli6Kg9vHOWnl4+o44wZKH0+'
    b'AnPxFuxGwOtuQ0A9yXgKleNsFapxhy0AXUlHvIBybfFk1SLOFVYFQGpnUvE+9bZWQcsRxG4teXEsIAYiYZWdAdlKiplh4EYHv7wk'
    b'UQrB2EZJbCWLSy52raVyBiIV3Z3rqPwQ9BKTJ+665JYWPq/+Wt9JwFbHV3rUeez/UV2yBCD7CHCNxVSZ3nsm70s0JlIEksiIcdmA'
    b'xURE75DZyIdXOW7QuWT+dbyuQ9jDloBLRQOzLF7Ky+f4fhiXHLmvwkDRGd/LDNyqbXsls1DQfAlTaqSLjllQb9ABL7YhmbGi0luS'
    b'ptd1utJoAH5rjtVk8oEXoAuzY2w18R41cwxVeHdLYUMhQGC2fRYqSHrXS1Uai8xtMQHZ0v5eZTdE0CsdsThFZGql6wkyYL3VD6GM'
    b'nhBvIaoJlqwya4rM8KLDktJ/T5GEg+eFu7wL6t2vLENrLsVeegsXN7jlX41YQQklItMOBTIDzgR/pwL9Quj/FoMI+B39W7d1I94z'
    b'iaCY1H9f+cIxHDp+9XHVeIciLj7LCnOZSGSQYX67Gi8uhlOThyijxRT9ZOZAL7w8/HeZfVge4pq/fwmcxDsDUnS33deinEI5+hjW'
    b'h7qha/PlTswqIWk4us3zXvhHCJ1FTbGDsqA3wB1VVVAEKSg3j4K0VtiZDpdUFUkXPNVxKjoFf2VTWMd3qwUtQRz/ky5oOpFjrOQu'
    b'AWmrVnx2jc34IW7ypxf4jhtiXC5ZrNvDciHK/gpf66XrFtalCAohUmVjBwEJUORszrOl+IeP/uK5v2G5LBWTo4tbLkm58asD1Yev'
    b'uZFJYYvnFCoIqScpU3JzvgaRlzMCvparpCDjn19AaOUFlFdOtX+RU37vKudGHbsipwC8LovFz/HIUkVPsOpP1Gq4h9E/8g+761tx'
    b'Kujzp5z2vEooOKjwru2UCFmKhWGzY/EKHdBMI72UIEtg+9TTMJR78d7Ij2nHogYwTHHFRv2+ZiGsuwlRjFXqSoVZLB4QZ+phwkAf'
    b'NbHpDRkV2OBAOqJoQP2B8VtPlxPGt8Che8t+AyctgyUZeZHl0JopSIgzhLRkbxQByHmM4ztonaMpmRwzaOEcYWLEprom2fTib+D8'
    b'Ng00F5W6z0AUKarKiha4nL5wY9wlzL+BEYCLM+u6IvQ3pirrBw9+ug+VmD8XdyqCDwAFjGTgB0GEqtZO4JCPZD48XAhvP2KAqIg1'
    b'qu3GtswL2QXb8ozxAXmMFY73DE2dbCknNjzQbiG+uS2exBkKHOpPdr2jQ2hRkXPwksKVDkMKQSNP7FlQTQSjLmQq0lblFUdFDMyQ'
    b'0wEyNHr6HlPSDkFWQ4jhHYkGYzN1DIDizPIliqo1/vaSlev3eg6axk/sTGaYd2fCqAjE4cySg4XTVJevOBdCLdVVo1gkuyNhnn1m'
    b'Vewe7nX6zgWE8XUcyYhdLQ33NesfHQPwa+8HrB80lveWYBc05zDdkb+InUzOwziC/PyiSw/jiAIRAx+O1LNY6IZvT68s3sDsgAWv'
    b'KTx/0JLxfOsdPoF97k+36I9vy41DHpXSKh41tHY20rOmIRP+XXizbe/wf/5Kiny85/+PIh+SDNJTGDBQlnl3DxbqQJ1ndU63KgDr'
    b'Etm3btE2HJ9Pf11GsDdf6NnLeIPM1ZEoQqO2eXHcqEN4/8eb6coUvUmv3g8+OqLMfNJ4o8kZbRquqWrUdBE8N9x1NWVCQvqO/WPX'
    b'MP5+DuD05xC90gQQ07LtSCIOPu6SMvpKLyyunpxgw54a6TOXt0O8Flv5Gt4PMAMpH25PZi6CYsxRa3RRhwVpn+2TNHkndvjwUV0U'
    b'pSifakYnzXaSGWQEUDbFiNwaPERz1UEbvd24GY0KYJ3vbI+cveFfe8dtMX6DKABszO0+ZdaIUfINXXbkJ16D7sQPMawkPsFnbth4'
    b'X0cuvffMpbOrL2vYWn1kMaiYaESrIxhhKQPM9a4JkdI2qyHhd6M0K2Kc+EiO0bBxp726YnJJC2SF9/uQbJ6myewwkxvoYFzbRlF4'
    b'wzisMX8nvvI5qe/KjGUd+2iQvDWUxVkoMkkOiAR4qCV3h9jnofNCJo2FG5f8/YOMsCxWMUY5qeTObKiHwajsbJC03DeGuoCDD3kj'
    b'pjYUL2Lr2NCmydmKx15jlYryPdukZPssTBH3ibzLvPKd7hdDcxwPBwuv7GzTkP4k+0UBV0VaP6YTy7EBbQ4Y/vqwDvbaK/r/gEO4'
    b'5pH8jJf7upGz6eoZPZo+5Ths3LdnUbBwzcRXxV7AJ3H38EvvIAEwcv9xWEbG5jWNK7RQO1zpa6IbvCXIU+/q2BgArcqfHyjVFoGb'
    b'dwTnhbCV463NC31UyXynx9ErbDanJyGpBSXCmhp0GNzhSJxbF8DZ5LjqbwyIywT6E7FjEQZfdB2BXUDaB0p5jXCBcRea+rV/kzhC'
    b'km2iuzjB6M+ZRhIAFTTAGLdG4QMk6upj/giUHdeNQ4N+GUXK1VCwozy5Cx3DH8A0wxdsFXrL/AYBoYfArFTI0WI8H3H6TiADvnl+'
    b'zwz7CChTJTvOP76pHomkI90qnFN8If1vq5z1SLDvlYNVdDLIrUzwcH8v7ItNed4zA8zcLBnxsQraCGH3x0YJe6nRfUMMRuw4d1C2'
    b'uO8VFssaRN+mUlwRZGO8sViu2Kz0sMXY7LSMHS1/ucsswTxXqFno3hAWnon32JcJYJiBSacGEcLPYkou8IiRRcABuYoR8wikPnOd'
    b'ygCwJUZgUKs3k7kUKouioLnWuGzdwMbdbWN/E9QZvNId/QEEEal4uOwyVe7ujsqXyCKMkUrX7smLZQWfwSNMN6IYzXDJVAXlWAki'
    b'Yk4jG7hGlEZDJPEX/WIl+Orwg2ZBDADhfyGS02N9MLErMuc18pZsORlsHMfgT/FA3JFTraFpkAdxA6A56t82AOgymF00+j/M7TV8'
    b'xciWg8pqGrgA4g9kPbcjAu6LYZX3P+QbmDDnpiAXSNsazOcmGxDj4CyE6u5e3lztJo7XkY6kny02IZUq2hfQGvG2a+IcUuKSlazh'
    b'G+mbStM8NZoJkA1SgVpp6yrNK3bWX3IjBDXLwDpr2GiIOJJUAGx9wXPuxHEXah7QrIH11eS/zfm5vw5IHAxJ/bRBVOxuxmEqC2S4'
    b'k45xjW+ISUr140aprnV6upFd7Dvq+kj/NPzD7Xh8cYlk7Dk+05AUNGu75famtr4EC+41BCcS8VFo0faTDb/IEN+UETmC7zdbxrv0'
    b'M1iHtI1st2z9J4ISbTsxhM/GSuCYYaj8nlD1KSwEf/gB4/xbfsCwhSgu9fC8hlflW2aDc+baSyvA7ZhRbtNwJpNW3YgrF2OZoN07'
    b'SOdw8m/gHNBt89TIrLNxhsEeetGFy+GQNY0PPxmhX/Si0pyFhe0dx08eUY9cDAm6pXe7/J+m3WvhEt/LOqN+J2+BRcWxPIBQCKhh'
    b'3hdfQcEcjLJtO3USsUWUp0Og2tiEwZJbQdZjwEV5XH9wbgO4rksEgs9FKRmEZLIDzA2+fHZsoO048jPyMFw9SEv1RvsKJVw65gZe'
    b'VP/6ek1cMHcMPEEYvoBhpfJl8fYS4rh+riiWEXFwShbnCmuzM90fTQQjEPIwkANyjjXGi48koE/QcVpPO2X9WYarx1RQYZVW34NV'
    b'lXyWIZnVA+Liu3wSit0UL2154rsMYaZRjdXCQe0kGfv2nHZvVdPn0WiDYszFywjziNVdI7grDwIrg3hbYsQFyoFjPgOoOomXZ47E'
    b'qVbhNNAvSa7ta8kRPeyR5S5lGzZVn1v4C1NO8jZfrCLjln2zK2wEN99cUq0jc9vc1ruy6K1Sav18EiFuYE5Wsw2EbuzcF23h9Z83'
    b'Nb5eB/MOlPFeqGHQTpZvdQQuRp1dkmhZvYMehtWyM5UuskkztJpSKdwwvaUIXCyd5KDt5wlFzdWds8g8BA4iu/eci4GNw2mrRJgC'
    b'7v3KtpzQAqN3uSDQCjRsXkA2enFkvmJiio/fsu1faKq+wqeGmI1kdKbPTzSxBwDtx4vilHft4J0qISOemP7B6WZMdKrphyKFsao9'
    b'n54jVEbe/YxvVjaAogJBiZjTCAXubW0UiD5IqSX5DUTpKsNAP2Gg1Zo875Ief4ENTsOsmiAkXJ7QzBKoEUfBna0Ci2ic2wNRyaav'
    b'S/w8ch2QxHpj64Yk+2VEF5tSwSyxLXXAljgt77rBdLrRKrwzPeFWzjT+qlRaRjgxXAeALzh9OUnY1h63Hcmwaa9U1pcMVzn4VM1A'
    b'aJFQiJe5kKXhR1mmJyMCb3pUqkZMY5dGz3d+A6d6LUThQIfVrYVALiOmNNcBfofev4e5DT1wxxosThjjvmI64pywgxqfySOykRUZ'
    b'CbbZ9SPGKOiGRGFlFYOR2yoxhEKhlzVm9y0farSAqzJmyS2WWsAtcGZUMe5Pz5HaTT4r3vfqSMmVeBSv3sVDQMfpuDRFlTEH5cb4'
    b'yifB/t3YW2esie68gjLNsgvme7SryH6haTrSM6VORJd3LI1Yzm0pVaRLilDFJfQupENUmSBc18Oc/y97Z5Yl2W1k2wnlx0UPDObN'
    b'fxrP9jEzuHtQUklkksyUsqpWLUZkRPhtAIM1pxHtBqusEmzdQ7hExxzuUvQMACrvESRUoTaWTJX9IWk9QBxg2LnfFGwD0VPV7KrX'
    b'rneTBz6BGJhuauIlSRdjCZ3A6DGugoxrP+ET0mG6kWVGpcYkAmSuloe97kkvFmJyjGCguBbXgRMLEuoWxuHXIes0mC0lnNRh22Ka'
    b'FQQ3dRzUynKBb4x+IQ89CAA/SaAC7Sw9g0TuW04BocdrT9YCJJUtRd1+44uYar2U81oN1PzlJeiO/hhNp5fvADmMxZB5XWrbRFSp'
    b'XuIcGwfITrvIe1KvGfaPwnPAZgx6L3Toqnhaxu3Hk2jATMhKDRBVC6UETWUekTVGdt+hBgB5O2+0p1Arw7uDXn/I2k2mW6FywqJT'
    b'Od7SXODhcHDeGlGMVPLM7C1j/tSklRF5Cn7pyDBFEQXqbu6L4qKpBpj2RA3F6rO37W007xAyrkQ4Y12vJFSeW/A7Hh8Ngrla5RI0'
    b'GFaSoSehBtlQZNOuwzNW5CuaLdJAgDCJqsRVl5bfRxjIyZtnUyqGF5idImqjXv/O9e2IEbLabRl2/kQLl+9Or04EVodRNhfvQC47'
    b'XpgEM/gJBqcn9zvYwI3SS9brtTGimSNQWkoHcP2M8ZGmc4+PXXJsvyqN+JotKpwKMCp6KaPx1o4r89kF9RKSrhRnOPGtlxIF8Gh3'
    b'O5M6o63f47ECfEdFEG9dSyVpwg3XBVU5TX8O2FdkqDhWVHo3NfHblh+wnyPcozzOzPRJd1CslzDj6JliNAmZYj51WZXIkDFNO9eY'
    b'skL0fMs5gFXTvnGNLa0WKPCthh94lUipbe8UrBHXnsa87a52idIdbLpP9WScjBga/KQ8MkCbFDifuaAwIyxPSKVjtEV+faKPBj5k'
    b'yyMjXCE0/j2yDz6XjIPkJl3pckHiPhRLWGAjPVvrTirkcSDf2Ww542JmqfN03VhV22j+IOw6b7VNl7D6eMOrbWk7hq68qm37cLEg'
    b'suUzYDoixJDGlsw6yA2ur6Wdahb/nlfPRwqrNGZesjLFhagOebWcbkMOR5LxxdUnZIsgFfgacuCQClZJHSqVc49rB7BEpI7O3Oq5'
    b'4wSxw/ZNEKCcSm9sZIKAPP0mNL8OBf7EhKedrxvnoBmMWdU5h5AT7Wc/E2aTL8qFkSADMSMcwPS0BMTOq+LduyI9GQq8lj1tKrBK'
    b'a/nJhstEttxW5Z1mscU6sISXAQGk9h2VDzBbiSWVaxAMYwY4Wc0yZlAEWLLrTGfmTrbGJqXgu0T4cE4WIlS9hrc3pykVbcljwuJ8'
    b'S0lpZ5Y8y/8u2aDdLmCezAY4Ix+O2gBuohtfQVwnuwPceH0cvyuIBjKBYRN+1K5Asu7ccgNwpSD+qbQBC0eT9ntwOEjH2yI6OBDa'
    b'AmR+m222o6XblKIJojQ0/OKzxYF/K/qwl3dJClcQZ787nwq45CDUSRUCfyaZFk+3Mp4LDEP1hV+5mSFWcTRB67XklAr6bbRZytcT'
    b'uq8WPOoYVkRfG4MJq9iSq3Ejgb3ggt7aykiAqxkYlXDx4WSxy1iaGGQkoPxDKzLLV8puO+GmuygSCcBqgCDNxdPUwxbI7YsKzxOU'
    b'oUnEhrHtYlcwrCfJxo5+rv2FfYJvKP9qJFtOOOk0cbUc5wM2mERsul+mrSkpLiMZHBkm9a5disOVtYRQuI6grdyCFWGLf78815ow'
    b'6M1t2aTaA3v8uKmEmiDSyqk+KXcKPiv34OadyQUJyYNW3NVhgeZM6urTMI4uJvXoRe1rUc3oNEorFgkRssQoSscD8uy7Xw8xHFVA'
    b'Nd2GraWSkMP2a2aJQzSqo1ePxYKFCMApcGk7hCbBvtAFcVTDPl0ThSGNwqQQ0fMGf2Bh5q6jTVd4rTFvycoaoFrONhuuQki3X44Z'
    b'OH7aQrdApdMwIl1Wt5bzGY+m9QKGlBwBINRGB8n9yS2rfUTufHLeDZSrrNvyB8Ff3ChbxpMdpeHHUY22hjA3sn2i6K8qxWKhvT2f'
    b'KEgsbpMBeUUue8OjIJ0DJihnaDbckbbcQWjqjJe3rz0WCJ9XCqohJD2xjMscxOou+7v1ZqxMjuw97DYzZYUUUHSi38KEefMIkxwJ'
    b'esjSLQIyKHSZzO1yIwt4mM245bpHHh7fnu0iKCrHJ22M8lJywiryzKvlWyXpX/fLuus8goR5UgGNtIFFqf2Czkj4585FomUzOTqS'
    b'x7T3l89hHTGuIL95xaPic/qEF+FV12LCy7oagKDKPPWGJ1DCMdb3TsiSmvQLlzYfMIVQKO8UoKZ4K8S4W/SjCIbsSkBNNaekUHaA'
    b'hpL3R+2w9MWEmSYRwKiDGBydvnNdQZmnECoJPTtVQ49b+AyJ8TA/ucktw9vNuThfpdCkxRSlkKuyk7+0micYyx9KlvMEJR9TBTPo'
    b'LQjMSAdgdYQZW4anLmWV41wsb9Ijw1hTAxqQ4Jb7aTIgaIpTHc2LYkM0jJb0FQ9AB5f5exxLSHMwtuk0Tl505YHfR0jpL/kHIO03'
    b'MsWxj2j0J3oKwzCLHCtFKtEH1IRvl1efDdwsQt8X4VjwSZrpr0ER9Wgq2m7TBJFLGEVv4swWZHz80zXRcoFJz0/tNZbQOZlSy6a/'
    b'GG18IiiWFyvnPxSn9kmZCDFzQCp1RyMfgbLOsoz5z6BFOAOZL6w73mRJW+IoAWgCsXbe4Q4FjJ0wYQzKcAd6AHb1t5e/weXFDg3B'
    b'1ooZwHkpyeBlTwgpOcyh9Bja+c/rGEMUKTRrPNZD6Qtojeiy+Ny0rJo1JR+77DvraXS5er3M6A4cwVbx7bQ2qYQEEUNLgJYXWLgX'
    b'NHoDoRxO8Q+GHLOqFk3fAwsF5dgdfGsxHpCpCP6gshvZj4aIOdFiUJJpnh5VCwSpAXfuNdqxx+rBwi570Nfo3owfyKyhhx+JDHKs'
    b'zJoCb8NRDu49qBHIbFDXOhMSniSrE+G+FavErtXeTncnS3DuQDFPNJORmll4Ozixn1YplBsI03eRWOJg4Wc6ZFqLBHAeXatdX5Ad'
    b'WdKcXCTI9eBVeIUuOrlZrah55yI5QNBl1fXSIamiWJWXMfWAtp5qQqDywOWFMoyoNpAoGTdmbsO5QCM4sQ70n9Djy3NK9M9BEXau'
    b'cT0TCsSk50VgNfWHa8gLuUTzkVlGriQk3Eva49LSYGDRs6ZhIRU1fYIP2RwNMkjmW6KhkbGk17mTJgeyiYPJrRBYSIAEGJuWNLce'
    b'NKAsNVs5RiQRQ3jkbcxTgmU/mKGyOmpIhdo9PRaME+JANbGd4s9ZjBdoyBvLtoMBldNCZN6MOFvpmTKDTwCfNAMI2unCyns2sh3a'
    b'XrYPskmLwnsvXis7PnprwXhK6Z7zFFGodd7YA4ck/AAdPYOA63SvIeU6jwO63QBeuQ4+fv3U+kqgNzCPIKv4kAeNgnVyTVHgwErO'
    b'fLkr2gUmgrOG7W1PAt+t7NhZMZ4ii+Is2EqRotslZjJ66TXct8PWQLP1Fwmvgvnz6YJ6ekxzYPpcchY1PgLed8YDM5IDd7/mhsiQ'
    b'jkAfsmFIT6G6ZcIM6J+EOTE3xOFn15WYmwqa1FbIhZ2hbA8J6ozXhGc6HIv6RxyYdP2lILZTqKaEA0LE3rUT7YIHGdLEJGlPnwFg'
    b'AVZMHRScRGlXqzXrkg1e5E/8SHzaK94FuqBrvhAz+KbRocvkGRAl+km934kOmHNILa+JzpEO90lEDDQ9Jp8hoElUYjALBfU2bJqL'
    b'QY57cjH/AL78wiFYQrPp0Z2reWU3d8pFHBacZ6V0OHNJaRIAHur27OAp2F4vdwmpMrSLG3dOCJ8h1O61hCS22cKUhh1ctL9jzu59'
    b'YSqKXp96ORtSnMMqLbGjUNrKjD5OkDQGwsh3+IyADgpcrkCsOVDYIb/scy0lDWY3grw9ADUgnO294WLtEgCjoo3VIsNZ4KZaCmsh'
    b'n9FikMwYiOIHVvG58pYIMg1PfHUQMeDCnvgOchp2ZNE70yBHU49V206jhIO7Ho6ht1GDrg2o3XN7duhwlmgYuRjqpnZrZb8cVvmN'
    b'enNa0UMrE88c2yDZN20NXDEewCp0Vq7AQ0Pz8ThkRD26jvTQvJg8vai1wpEHjTuIQGvHq3QAHmIPdzyHoJ394PPmatVd2ApwDXoF'
    b'KbxAMHqy0IXNcNZ+Y8LAAFgR6OcQmdsPNtFh8f59PI3ekpUm1RsJKhJ8BF+UV6THAhkb8py1Iqo0BCvJ94b1W83n60JLqNB7rqti'
    b'ZBaW0rwbtfr0LUavvCSEU2zdtRSnBs+J2dCYt49u67y0Cw+BKy57k8SH2BV0zXjTzoJ2b716pANinVe49x0C61Br5Do18Pshe2Z7'
    b'tA/J5l4ze42ZV4+37PrQZHPd5dh8ckOv386ncsM87G48p7OePXK8dwdT1Rw4l0zXH9CgRvJsy2EJTp9pqAJcGyOa5tNbs6ULJHiz'
    b'AniAcHGjcYYUH/5qT+xRq5OlxOF79GgsO103SKOaxUylukGcilXknUPZZcu8u9O6ndGcHTQEAF7edBMlI6nEllQ6lHrDbK9WmwI0'
    b'aU/u+wYJ13bTzskMId0NqTNTGBzIZGAXcQYcG7znutjHjkojvpXZFjkk1/VcmglwO5QpLqNTU60RXmfqpXVQz0rJsnVy4PbCCIw1'
    b'w92SCZSXkWATmCzjOuwOtGDai3FFD2/eXJOxKkV/4M+HfFHPI2J29kCYmXG/7fZADhlJ3S8sJH6rQALbTTZBCFjG98bLreHxobac'
    b'GK4j4voDSxpIjeeWEvBY5YmYgjkniOJYNaiQPP2+ZIQoZS+dEQGLQTxVy76zNoB89SV1+Mh91jlLRHZbtAU18n7fMGhvpUc3kAsD'
    b'QRMyET+bvnVJodQNMIS5yBMteBFA0FIIOQbs0x/I7TPG7wR29C1h0CUDBCI6nd50gIcLMxBUWHdAj0f1bLGf6Y1ScYJsHBHZFbV3'
    b'9KsssuM3AP/sRnZ7zvJLb2+jFb0ZWncUUuNi4KVFUK6b7JbmUEoYTkFcPEdSEo+RcHEBI3ZrxXnjccMLEKRIWNntPc/N4pHWGePG'
    b'9qWebgzxhYGXsUnxOp1XC5iHGme/Zifg5SxM3hbmBu3UXGJJr1JaOQcef6b1Gm2s80rrXc8tgAeOq8F7uZdyp6T9mX1k+6Aj/WfL'
    b'f92sHhAcDiAXDdhkhhKTWJfaoME3k/cBlRBHqnmS40AkAySTSb3MyoE13YyM9o68ABNtKho1Ep0Z7YdEnOpa7ZXUM25J9qSSeguR'
    b'kUt4Um958B53dVj1ccima3vpIAokdqR04xuW+RozbpesJm8/2VPAmrzP5EcO1plbWWFEQ0u+etjkjcMiHLe1iJaAJd0BbhQw7wiL'
    b'c4EzjOJq8apA6dZAFXPPC5myhGaR12cX4OiyvfR22C9c7voGr3iezHkhR4Oq7xmAFcQRGgvzY58enlVelFiNLIMNBCtFKcEpV1lW'
    b'zmorZYRpfNsW2jn0tPBw8LhwBYIlq3TylPAohwO3Tkxml3ri8prIcXcXMlA9468iiNPJ7A1g9ZahrVzOmGutiw8QqZkaPQH6EqsV'
    b'/ftJB7pDm2xdl0+Swj32lXXElhD+55PyMNIusp3S15uvZAizMWhdMqcqcTUw057rTkiY4/PbSa1c4GqoVYSwMccY585+MaeaVO9z'
    b'SLClevtEe8YtGHFk7MGH64AF6XrOMp+fw0R3f5jo0pP7zia6P7hfbQ1ZBiwLV3ewLPqwJM4OyRQXlkW3wp+VpzwCmiqjuQU4vt1H'
    b'9vE1lMmHO0sTgEECDD3L59xdpMDDpa6XOoWF4nhgtARq9GpQEmc8E1ikb9K4RUa7J/eR4YbPTqvmVQhfnBY9eZIYFGpv+t/3uSQc'
    b'hZcBHJSu5Nf9/oTgCYwV2HhOuP6mNkHt4aEiGSVMIGZqEpMmyWqwpwcjb2iOeV/Zgi56rnEGs2Gyf4+A9mzQ6jm7h+CMTvVJqWph'
    b'502os7QMRx28oo/OWFA0RicSYo7rfZD8bK5JV4WxmTJvekLP3tLWLR+IjEeoaVsMu9AkOwnATIa5YpfDEpk8NuNxgQPJE/Sl+ysA'
    b'FHmvUHlTR59gdSEMDjZoh48jqCbQIrniwVECJ96pf4DVU3uuHSgKU4jt7Gem8S8PfzLYHvm4oFdbUVTeYsoTlpWHMMo4SH9fgDrL'
    b'FPsrElBO7ieITvILkaTbqsEFEKnf0k1gifl+qjCWz+rPm3Pf/OeEox0etWxwenTdy1Pq7iPx9VBjtEMdlaq0MUJ3pzuZSKIOALJX'
    b'KC51gVaj8cgcHvgO5LEbwgAq9Ocq+NPeo+w9L/OMWSLsNjBQ5wSVhWy8ZbuNyGmvPmzwlmhCz3muNgqWy+j7nbTtQ8ZHwKWMBOgm'
    b'2dMcL3i9cCf9GjlXdd5ASNze1Zz+9uyVchSdoJvK+qCV9ATdHF3T0ZFDvYGH+cT8Z5cGE4AeaCgOxKXhUtTvWrOYX0PyE9xRlQBE'
    b'be2NlP34QUciAbyoepTAQtLuq1//wI6ERgkhod9czuNqKAPByRvcKwOBhFXy+RJEAbX8xMorghkzdX35p84oCNm0FuyUCAj+MuDL'
    b'embE+WglzF7hnPdtq9Zc7WWY+nExEKgXTLyZlwIIzrZN9kBkwbORb27vFuDIBEG8ShVJRAX9WEVJHRR5nDBLmRm6VikSjNqzbQyF'
    b'DbDGqNF7Q0HYP3x9Xcl443QJEU1F0xEiQVOYGaaAyIB0DtL0UeUs5xBOV9wH0rGP8zjaKvnoPrengIJQzR4TtD6LLyhHZFViD2Gs'
    b'K1vByGz1lAlFi3TRDbh+ujRfBlHwzhlwFlgvTfX3j5PuNR4D3mTlwVtARHhSRnSfB5ZaicAg5ZaU7AsE4UoVidJfNZrhOKmUQDOQ'
    b'jsOm72l1McSOGj09wjRFwxTsZVQNmdYSsX59X+jIwnB7QUkgWQhN8nZobfnz8Ez8n2d6aEsdu3r6IIsWwlVzGAMWcnZvY7xOCewJ'
    b'IWL2a9JsKTKVYcCbIjPiwWWuRBcHznQblyqGzEC1FKS9H1s/ct5aP/JWTuLvnLdKwVF5awelqTfoPt0g8OR2VZLpD8B95mWCq/Yv'
    b'OpjGDqc+7ZU+vNWrBhA0QJ47N0FBVXIFeVGMO5gRzO+XTEsQ5U9JpnO9IEOCcXmMVQCGNOnUxhJGaTx2NW6eyCyUJLL9g4vh0jXP'
    b'PhlHXKn6pQciQ6BIsYDCPk6cg7sDt9NJ94jGqMfm1sSdjhpc2ZvmAxSp2R8NmJGlGV7OK56xsUeaELhT7GBInuVpYwoEunC9R37a'
    b'5gsNWr+mhcDiDo8MNTSm0DDp84BAVThychYg1HRcgKUKSUOoILdPP6tJRveyx8CvEhztuUcnQ6OdkiEH7S6Wr389XR4MvfwWpxe2'
    b'm3I6/DOqfqle/oGq38sCJJsgqnuIG5JT5IopTL5zX6CPP9gX+BnD6Q/aBujr72sD9PXeBqAp8N3aAH9i2W9X/R+X/dGRrbgmRnWo'
    b'Td5gYYxUx19YXM20Taenv1zc1Hb4lD1mvIES4is1Fq2qDRzX+37p+E0Acg7yXo/bGZ4dQ375nSOZ5sNQ8msg+g36+JcItXvseDoq'
    b'OK75EwOHDJl0hSQB+H3kuPf18e2SWwwsgh7S+zfg0gMv3eu1K4tAI0Enle919jnU1iiiwHlbhCOBnbfy4+CbP5wV567R92801+uB'
    b'e/1ir/6tASQUkVuRmW0I4UMQcA/ugdzNwsKtXaEV7OTmKK88+fWNTK96YHVqw9inufmMShIgfdOFR6qdTygnhVGqujI4C7lIlyxk'
    b'AKIRJd73czA+SbrBACSgA/HYEt1emuHdtU8lUDjAA/WrV9nds3Le7sfrG3fD9gDLkp0M3L7iKUICHiFETYLoZjr7+UIXsV0csEqo'
    b'fKjZxZNF8gADseKq0bVRLj6vxMSOI5y17olER0pH5JVQ1oSuvEYHA2FwW4hnv4T1Hvfsto3ecL8MQxNWB4PjpyUIjbH487Rab3UO'
    b'zr3v2z3gbJg08t5K7x2hjJYB4dfvzMK63EOjTSFnI5xxXSrzG92TFt014LsAvBB/u5X4xwcfoY5xlCu3H4XgfK0zIwVItyk46A1t'
    b'3SEy0GFm0P2x+/QeWv8maqbr8gGowukA6sXyYps4PDE0p7xm1eO86aSmo54M8to1rHo6Hu7hMSRLLEqwy6YnDDnI645/NnJGqbjc'
    b'v3w9mBqig9Gu9eDrS7YF4v4tyAjIXyJJ8ziNVGqNFtOkmfBdimXAF+/FMcXye/H8O4vl9VEs80IowuFZqAj+g+Uz5fJ7+Tz/V8vn'
    b'3j/yPSm//HDlsy2x93qZNuZbNf23lc9/3izq3ymf5dH8I5TPSIC91csCYb+q6e9ZPnf1Y0c0Trs0Dua4r8I+Aiai91ElWuV2ypM8'
    b'0L4cbhq14fxWeV2IV/TIX53hRThdyO+Y1Hg6ixovnw5yaKR0AZ3fzezCwU6Uysp5PIf/lYj+AIlo+9sSUWb/wPHQev4PEtFRfppE'
    b'tO73LFJP5I8mph2iAFQjBB/Wr8z0n2emFo3eMtMiOO9balrQan7LTQv52ltyWtjbb9kpxj4/TnqKR8dPkZ5+z1nOb5LR+t+ZjC49'
    b'GvaglDlDBvpBW6WndgD5EEzUSBFDfDTEUoHYg4uDYZXIEYga9lT6czlLG//3mb5BwsoNO81xMPhe+ej+H8tH/42m6Ccaan70SL9T'
    b'U/R3pKb7r0pNEbPg+Bkh6wHe2sXduAYo66MnJRr7M8tHnWpi4bow9DjTpUoto4EIgVuks2NJP5vQMCgV3IiFOGPKlgviXHBcSAgE'
    b'KGPE9Z7vEkKfL7V4/xJDqZ7/4Hz8j0XQ9nzEut+G0Dk/Q+zvCKk/STX/Vr7L/OhV2/8w1fzzHv00cnqPpnP8h9HUljQLuWOW/f2C'
    b'qUtmZyj0RskfCK4/6WgciflXvPtNrW+B4I8E1PfSXpW84y+RC1iYh+6LdMEM1CX7NZGcoJFWVPqY9sAdfry2h3MjtLpasUPSAs+I'
    b'IRTFPpZrELAvxgzS2gzzet4ipBcQpFnaw89Edv+7xNL6GSr7j5eOckm/0tF/lI4yQ/0R09HPANrHH0pHHUaB3JxlEHs933FoP/4r'
    b'h/b+wNaU41j7Y/lq/Qyv489rpf7zeLs+4u2XADvHR/j9S+Ptr1bq39NKLX9aK1W8ve8/0wep9bPM9Nd3nulHQozKFF4W5YdtpSKn'
    b'8ie3Ul/WXDO0FMmq0CofQePAAncsxxsJ9wnRJnyFBmu4uKqUa+Xi91FhDfnGkFLyx0/AzX7/CaEyN5lTS9t025Vweqfru/j7RjPn'
    b'BKGhCAbJ+wvJB2K8rbBJIEjLdHuDA6Ov4B7JpAXt2Nfp/fYDQ2AFBPLDr1Ha1JCvXXtZ+sQyee4Qol5kqicMapF2lD9EsJUs+B9W'
    b'zAjIV5HmqOvODj1k0RtWcmltJcPaCRcdcWmqBCRqqmJ8/ITUu95+Qh1pbK0QVkveSlvyEixpHmb/1JU6XIsLV9G7VJ8Gf3fPlCun'
    b'ZYKGUGv34ESGbyB5Fk8VRkl3B2d/qh+/Mdw9F8HdEk8V7C2iv2PHU8XIHvGG/caA2uNfWS7FP9d/5JK6xDELJxQcg2cPFdmK/Ys+'
    b'Ot7Ig/rmCHqdRI1ENspmpcycPX7xPlh9PGvXF1gocGHgVFzkqm4pIeDdFuPOgqBGPVB7QnNECSSq7RE12LwoEC26Vvf5FqxdPO+R'
    b'NDPngmj8++UDe+IGMWPBoCV0GkiisfQI27NOpJBWRLY5LByf8GliOrultVlnLjls51F1XblvP39C5Jm3n9C+tReJJKtXWE/1vGch'
    b'Q3WrILyt0jFKO9dWj/1CuadZlwH5cjllSRsj3DD7bbfAdBso9a3cy/hAWDIfjovP52/IZ8IOxJUcNR2I/RnJbqrYKLpXyje5CIQH'
    b'g4R5Dr4vWcZD3l+xeGkw1I3hd7kNBqTos+Asct4k00QBKl85qjFWB4T5XIEGh/NVa/UWHq+/8haQ5QxX/qXzmP/zP90G5fw72wBl'
    b'2JqWGl/W/awfu0JiPR+r/h9uA7Swt71uV+ZAq+MMIPfpioLnCb3d9WftExfaQCEMe4a2X5InJdwnOeEwSY4aCKlQdZbc1+jbwh3c'
    b'3loK41iejtdphgLsQAada7cCcO5nkQq/Hoo0sdtG+/65ikWWraLIHfNB6WZXpEaq0+zEJutyk1+uDmGZCBqDaJ/58irwyxDJex2C'
    b'6N8PFB77m5NoD1bhPPLq9uBgn7OQ7Q6SgSy5+3SqGScHBpA9GppTLl/QLNJVW1qw+8YJS84GsuxPrIHOk+vVxfirDDxo9D/rOn4h'
    b'bb5R5mtx94uYgBVE7iRkpEqEAOSZbEVuuarlJhnQTud6HUUYdA5byhkUkBJelPBJh0OkdLi7MktkIzG1o+gOsU9MRHr/KkseSTma'
    b'GpADh7vTfENzdiIfl7TaB6205kbcMlVGE9K9bkhZ5cjosjYLSfhGvthcVFr1jeX0tYbWVpHMUXU3ATvgyDtQdVoh3klQPco+4i3Y'
    b'wf0cJB7H1bcjhbZ3WOK1QLi1arsEdQbvJOiBIwRlHnmQYw0TZgKIe0rlJM5ENgzkDjKKHUuwTFlLjZoK4w1jriea5wVFByscH8s/'
    b'b4IKLAhzwuzKVTg62PasFOZARKTmN4jmiw0UTvaj4qmJSIQHpSZjsoPayijXAIWNc4Zr47jrfGdvtcAeWZoxpHPdP1zlvfZAWaZh'
    b'+75q1C4TGwq0Wf3FWkhD/bv2W40hjq11JLkyWpm4AYSqc13SS+qeBKGjhvn42Sj++cs9qi6Wi4EeWoeHQtIPWhnUYnhuK9UNzVC7'
    b's5WLyuRyF7RFuoF0aw1RejkKLOifNV+uNPglAFAiniBJhxDTfb1wWckhw3CI0AsX4eBI128hszGnPG8W1u4s2cPI/ss34GBBcqUg'
    b'dNSKug9YQLao/ztiarWJauUZ/iBz2BhvtjQdQQwM2yt0SlO+EKfbBz2cE2+V12Kbspz9OviwdZamJVJpFgT7EwdfQ/3mpNoCFtpd'
    b'BlNpawOpo6ZUDoajI3RjwV9IA9UpS4gWoStIqzjUlhqKVudxnWTlgkQiyu5UV7IVQcOvu1GFBPXxhkkNXXuE0jA6YTeDlGsRgTdj'
    b'LCbGtSSHxE5ii+fyuU/3qN3ly/yKocgp8iuhgkTrFIVk++UUvcN8jpD44vpXnHFTulTuAEv6Vi8/VyAwdOKyp2dPDMXgErLutlvZ'
    b'h3a1sZ0prBZijy+PKg4TezNzXwEz+0jMVIKyQnDnUx6vt91exspRxNXnS3XgCefVCZFthj4ZwQPJXPfYId2SjN/IjE7iXTNjNFJt'
    b'SPSNoI5j6myvbqWhJoWvHdm79VRUflBZWGNf9wjEzzy7w90XJwtR62Pf8uwwQHG2HEHZkkG6CaF7QHFMM4BNFvsWhSiL5OdkGmBP'
    b'H1Xmfl5RmeRWcvrxZhtNgxPS0Ow4DI2QsgjbXdtwY3X6mTNf04bl2NzeXUaollPjh+kv9sAdo5Yc0Q8/ElUcTZojr6Z8yOLbDcJR'
    b'8lQFQp/s9NZVpUSJo4eYLcr/yGDV5wpZ02ix09QpS4iVoY1ZompE7hw7nhVQ08O5hVBh8dKGboyMfJ+aSqA4JOwzxr7SVPh1kF60'
    b'LKcXmvHSrY4Xg1L9SGlXNhh5qq10Wy3rpWN+hELICAsxEkH1aIhjtmT5x1ortMkeSWqujmn01YcFY8vQpz7XGAGdGO7xxsKCgZWt'
    b'2n01/yxVkA1FS3H6tV3eN5MZhBw3AN3cQjTDHA/3Gk7MSGw6p4K7+1jeZM8F6dxXGtN47TNAi8/uLuliYXBSeI3mzr0cdSj5YyMc'
    b'qnKIm2Gm4VkN9uTYbD41CSDcI3mKQBzqkeJT6L0kO0Q5pZ/uy0SYvI3b0U7NRluApYTt4CNNXLq8TwxhD9RVSquZbiht4RP3pMmn'
    b'/APRPK0hMj5RHEPfOczRSTNJOleIvVp0I6xvCLwpGmZ/7KCqmoUHdg3Y4VxNefqOkHuvoTDWGHJETOFmAv8MFQmwfEXmyOuteduK'
    b't5u3lfiWSruGnyTTS3dBMzUKEbKYb+X+xN02Ax2qG81djGW0ackBKhk7teKPHB9cPXhz45zXFh66pyRWbKF1HKxii1MYl2N5tW57'
    b'GEBEfVzSnbW+mow3w6usoQ806TuGmxkpLzY/eMGPlGd/wDlGcSxtGQuwJ/xSlThM/DJCI6NL+HE+NFDblXFDm5tKL4+bgkjrbntc'
    b'j+eiUUeJedmRqCjmZS61LtNn8hE700/uHqvnYI266VN3uCdOd9fkiFWOsuObV1mZ0WGwaG/LaJ/o5kuZEjWbFp68JNyWw6zccIgJ'
    b'Q2mPclOWst4vIbWwisE+emtTLEaJU0p2KwqFSaAjAa3h4TzQFt7O/nYVZJD8zR2Q1Mqyep547dYsyGnWIsONeu1ADs+d1fWS4LU9'
    b'b3uvjKxWcTIcUi6KYEgKzu4cmW6iNwJqNhOUhdobezghsHYPDOXqnS9QU9axSr5tijNkOmsS1yethh5a/QRK2L2WW0cXV964kOet'
    b'fL/Ohxrrz1S+kdj2sk0LCOROMVr0DOWVpGmq5xJIrKDr77mEbVkSNVeukYGWmPfnSQCAxTZ7WC1zB7xdOYQiGBJzLfS7Kv9BspTM'
    b'2ZUwySXwtETRNHOHirePlR7limeiermedG0J2yPUD9I/Do8+UraT588QannPeObqWGNKmeYbqnZovoUDZUGB+GDRuEK1S3k4K+ak'
    b'2YZaOsxbRlhrVMS4cMFYjkdOUrTFo6Fxsw+1gFTZkirBwx4oY5XosVDf2fqZ8SQxNz5eKT+SS7eVEJVz4dDBhaSFNwrpHoZdYXqB'
    b'qyMyXCdKq0mwdi1ZcaGHqpW0VCoPRXTgL7Q5jhpms9y2+7YFMGuWXZVJFkqpkSUseabXKxiPl3GoiqrpaJsA/d4bEhnjVe+F4QBs'
    b'aS4zixeGBdGrc5XiRe0u3hizx4wZLu5A2dIo+NpUfNH/3w8qO/kbAYrvrDcx2v+A3oTwT79kJ/8VdKWdD7DKpwrlL9nJP1F28k9V'
    b'mRztP1WZ/H6akmyzv1NTUlPin0JT0uLTu4qk+ipXYvIv05RkrfzvaEqCYsenlsT8Yj3+VpXJLtjmWVutnZ9Vd9Ke0LLwESe47TZe'
    b'SmyIJvxETYxiUc9GGx2dLluolp2nJuWDXazbeFgAJcvBOz6k89W85Ho9zXyUrWmwUq+j7MI6Paa0vD0Bcrafkw9gVkGxxms0TfHR'
    b'eub5WITD187IhXfHiUyyUiWugVtqbkDCXDYxQPU/Grc7NEJWP3bohxi+1pmVRTX+mtCIqjl/Kyz5C43430bsHuVfoBH/O9GH838W'
    b'fVj+IiI3VD48UYJfAPKjxvyIfjRDvJPAalyFWwRW2l3F/h4FiOZiz1CCg4uDD0pBUXCG1VXvOAWn1FqedmsU5vyBJZJXzno0/Yse'
    b'8SK1D+9oPVtMnuq8NTpdLguursa2WYrE+vZ8F2Z2X38BMzuQexwAdnyXjyr9u3C1xy9yzA/N1Yai9our/a8aCj8IVxty1d/N1Q6R'
    b'zH/G1ZaF4htXmxD8wdVmCvn9uNrfRWV3/thNTktr/wfNdpgz/Lk87Z9eZbd9UvT6+Sm7nizvv1h1lwPv71Ld/b1p4HvaN9qfYLbg'
    b'r1yzv2PpxxjfIQ380JcYf1hf4rdpoIteEl1ppPL0fsrEcI4fNTH8ET0ZfqCYi8PZj5EY/kX2DHNibz8evyTaQOAYeq7pAWl5zbgm'
    b'YuKo7gVPVxTkZI/SHPjY1HDcUXlcpN0heLErokZIbYhOttcAxL21b+PS/qaV/C9iNFOFvUv7U0R9CD7fOQ5/b1Gfr7X3+sO190+R'
    b'LJbPEfmPKdH7VdTnjzje/GkiPu2vFPFpvxHxeUny8LXdCDuhzPk7NH2A6ql/OCyZ6+e7avx8Vzuc3+d+o/Ttv9n9xh76Z5X9n7nh'
    b'fOcqnH3yWVP/Z143P4WzzQe06Avu6Mepub+GrPm9Qta/52/7nv71PyH9+/4lNvjwVwWt9/wvSu7v4mtTf64K+7epXv1M9Xr50VI9'
    b'rvA91eMK/wdSvS+dQEjqP0GqVz9SPXtVP0SqV//KVK/+yane8yelevUj1bNX951SPQs9lnmtiKWdtwYRI5bSgzWsBcOIRRtp8jpK'
    b'yosNdFdqTC+E++p7x0zc4gtRzFtHFZ5nJQPZjrdja4Nk2T27NA/ELh7Geu2hs7i485KKgdlwF+uBlRvsWK0J2GbDiUqCYNrG79Oh'
    b'Gn+8+fmlyJ71z5mBd8G2YLTxMPWqySvOIqFsc30HyciPdmj7k9qhE4bEUfjYKZCyAOLBkhzt52yQth9UVvJTR/LLIP13yEoyp2Pp'
    b'T/jR3zHy17+xY/oXeEH+jjD/2TH9Mln/vjKSvzvOvwX2OT+ivuL8exRXWP8I/CRK74H/r4zzf0r53/7O8h/b+T88hLcjAPWpyfL9'
    b'CRsCP+wQ/m9sCPRfDYF/ryHQfq6GwNfRDunaDyZC3r4M1MefYdD424zyV/74HfPHH3PA3tqPki7280Omiz/EgB0Txh9mwJ7BwCIF'
    b'4mWxLCDcQ7dcPRU2p+QEZn9L0H4Hi+NvjUDr/+a31E+jQmQn3vksCFH+hs8CgycJOBYD7PANAk5Fe6U8Ln9Z6zcii/3aai/mzuNP'
    b'cCIucGqJX7Rr05cRH3XeI0THn7F/fd/RkPDevvH2bm07SuSYpzzWcZEluygIMdC2qjfFBtoglgc+YbFjj2jaDuiuS3LEIUOx1Q34'
    b'kIr9+Ak9EVvoByWxo28gvPdANtG0scBlPIfZpJKNUrRyBoo4IkDZVvj8gYF0BfVKUflTROi1PfwQ1i/RtMbNWSll5+Y8LSgo5CFD'
    b'hQ9ylAfVDB/DliMBM4s5yqR4kNCHjouE2Vl5OIVacGNJUx5mrFN52CHelwVVcOTCQKbX1q5ukiamvSHbL67HxIOy/Wjl4XbSMY/B'
    b'niLtHGWBlkQx9qVE2tVvG3CUhPKa1l5BXtoCAYmNwohe9b3ke2b06vv3Qfa6zxlrT7JdCA/GS0LckTzTu43PFNXJjsilZqkeuh2i'
    b'9oCO1BXuMhIlrYXgIvhvCyHKVEk3pshoLiaD2VdH2bRtnQCgwR/446jKzWie2+2hKbz9iaMlCkGyaTGuLQFWK2ztVNT5+xDo7Zqg'
    b'mPk72ayE4hKnx84B+wO2WVyd1RbNN6tbLVTbfhnxjGFT2kkR9re2lGzZFvLxlbsHDUjW7tr1RbyuDU0g3vI/kvB9qjNfgdJP18GB'
    b'lmrR9kxP2OxhzIkyWQh/cqrao6kIJcbGqwjw2s7Tl4h8s+Ht41bc+VhM9J3yDiOLrAaCa9x6RVHH/r72iJrHtnoftMTiUZABHyl2'
    b'1rj1ofhuqzYD0ETDzNUHUDueozuTlSTLnrHdpxNfm5joEmO7N7d5MjNeNK1XiTSOi+lRgRnvGcHWxw6lGvc6oBQg3ulvvSGxDuGs'
    b'+62Tmx9UXpffOmrWy/KfuPNOIW43W3NfweKifugnbn1znMtMPe4clU+S5/MSWrYDQEcBpySKPyGzbH9pbJdJJX7ohW1daNWxjGKy'
    b'+LW80o6uUPODzu6an7V44OWlBK0sbbII5OfiRLO5YrTc4z7RBrT00/tEqotoZVRthuNTElTVlNnZGyat4Tn7YkeQbNih3V20Ws/B'
    b'co5meeOMtd9ZQg/SkPEY7CDZU+aqHj1wQ/HycCMaQD4bh2frtGxCwxgxcFusZ7kAjj0ILhINmxMPAuFUW80z2u+ETpoRxV/3gX9N'
    b'cszrpv3VEavd3rCxyGqvd6oF1vL9IV5OrL3XbcutuJ4oWxY6vIVBbGDvGWzP2rtF6BFYhZEkTDpPPBbnn9ulU+Mh0OyXbs/HVnGp'
    b'eeUSMHYRyk5uDeUYmSW/9IWSOsrCPVYuyUpB8tfvZJHTk5rnndgrsVPFioQnTzL72jLkUjP8dG3TnghoQnob4ZNLtmC1zYk8gBrW'
    b'3l9sSVp4SJBncsFRcZq2HKF3Shz31H53JGpl6nB15NOlFajgwQa1uIEUtIuVsSMRZX6mi3EiUtfQdHa1D9QVqISq9xOPCPZIfG7f'
    b'b6xEOyIAILVYidD7O3KF+UYt0hFt/CB7F09/gnqOorItiu2eBrj42IfzSzUCEu3SflzmgKPHngsqCD0iUoU3b1HB9Us6Qm/2jDuB'
    b'3Z8AK8z+ufleX8h2LeLx4yp2nDXTKozqHTICruV1Fl0xqvP9iBS3HXaPWBfsR7LZk/KWegwsD1Z3PgfeYCMw1Xv4vC4zjxc7L30p'
    b'W/KKBmp9YlPyetF0X7GUUR4gBmRqR+dosASUq3VX/EaFpcRxS6jr7M0Sxy1VNEoVLm2m8g6FXNcE5lBB4ZkwcLcqwmj0enrckaWS'
    b'G3OlvvKQqbJ2Lp5n2C1O0hxbbVeJA2hf8wN0In1YUSeNU0dy5i5Moa42dXt3Xgtr3GKhzDD8fqkB+bqujDqNzeWCsvDfEUxbLq7a'
    b'EWjd7CUHyS0pfVjmmDdLG4v+z/RbnWhI0GY6OgLJ/0SAtmNrxa03ZOuB5SnednGcLTO2Z5qr3La5BXsL0G/HTvNcCqGfEhJzLJzO'
    b'mC/Wtm3GB1OKFacOG2/NGqdORcUeJ5bAz3akLx5/AV3V+9A7OZFT0fa1Us6FgThlLPqi2Jyn6XM2Nz5WShyjTYxWZqxqu5qGHNqO'
    b'295sg5Ah4q5xuwZdmGctasnE+xPv34o4Owh3e16HzrrmK1h7xxbk0i3zRVnfNRKp9eiNlh2vv9jKnHXEckBbfT/kgmX0e+zQejw7'
    b'E3rO5+Ga2Cx3knHbQq5/d6g3LTMkXfQ3XNCgYeLa8wSd5HSbHZFv1B4kJ4/nl76BLVOzH7tcK1mKh9HHQuTGVW+oSO2TUdwdEc8P'
    b'H39cZ/Mf3F45aMsgdlL+ttuz1WQ5vn3q81Z5rTxp+Uk7DUMZ8GEEVF3YH808mVe40At7Fw+cnakTlQgHwEgAFHQ1qn9fxLaiLNlo'
    b'o0aGyGEzm+NdjwqRx/ZaLuFKu6zY0RGpMMlnw91ixRK2FW5Fh2enKsQqUk8nPOMJjL0jLzXzTH5d3T2Td/MzGSuB4rJWFtvkM+dT'
    b'MvmINEx4QuqVeGV5isWn4TdtdQwahx5t9T4pdNaJ0tvq3SqdmohXNPppxbWMVyifsNfj9dJ7LBRUEa9QAsKKoke8ssxTbe08fOgo'
    b'Ifb1ZLwiuOKulG+fEZC9BE8p9Pax//B69Da6JPVVaUjETbMLe/VJGau42imM1EgsYlJOsMa6KcRWKZORbI3oVRc6nWnwK0WG4uxZ'
    b'jp9DbXYU0ZeuZ1vgdBlwewIHfSfX6rBlYNHajgOXPEfTmznh8q6w4tZjb2u6XoSitRWKfZYnD65ODoOHStw8Yss43IzfSjT+6pm9'
    b'98z+jyaZfWP1t67aH2+alR1GAfbnqt2r62FbICU/XDlFs9qVajrWoW13tlN0CuikvL7x0TRr6dKEkj9Lc4TeHfOEokOYnU6GQ4Hf'
    b'/So3wr7eWCLXRJq+eHPWqgjm9i77FIFYkr1j+Al/JMeOBYl3rR58MgfOEsVbzkUavPbHu4ubKO0qNL9LyTaGxr0dFvvOzWshTCvM'
    b'U02366C+fPKVUMAjn1OfV2gfoTRuiR8zyZ7Lk/1NzzrGIgxbLGDOKJOLKs0+os1WKHK2a8Ti+P5YKELHvcfjsAeB7rFCAo9jHpSe'
    b'Qr+O+6dRgpKTS8ly/5MMaaxMvehWoAbsoZXWGf3vgqrZidYZQ5PdPTXQdpbI0uNGLTyP9qg4PsqOC1rb79fJAzqKqEjU3GZbVCcF'
    b'6cRN+RDNNuAce7SIgXjNlLC4qeQ7eKc93ipU3LfsrmspIVU+EcJziS2eBjUFafCr4UrUK8z2Su6uR6dXiW/QYLFkdnsbTZW/HQuU'
    b'+ue2vcBIDCr4vP2CL41lwJ6nLY2/sWrY9X1sbPWHbTfPGDj8cPuqo0YXaB+ExVuUXJ36rru4EscNnYoWEu3l48su0ztmLPqSs21L'
    b'uXhF86txd/bYetiuFuJ2iyMHjT0U/23Z9Dyx9ybNjhOecMNEmbzmV+T+r4/c4QYkV0lPQ+xhWvxp0xHHtuMWou7Lu9Bb5mi0Dx19'
    b'f+w5iTvveTJKPwwAW7R09IvbzaK0Gx/CtwXA3IyonuIZc5tuLKXpInv2T4ih41j4lWlVq79Z+RTgS7ZjJS7bX2lHxUpkyo8bSXQk'
    b'N3J2dB5j09lJYred0LHPr21tUoOC5N4nZi+vr18rO1pn6FbijT39tXQsTmYJ+VmeEZCKJ05AW/KHM7BFtcKa2vRG40I+vtaFyLOr'
    b'el+AC7lf/0gbhUB7QvB/0BPPohwhwum5szqeE6+c4/f69lVv2jCtu2C6BkO2o/BQ8/YlUmeAP8DXz3gUaNc/51UfP66HCD6kgf8d'
    b'YXcH7M6WlnenkRUf2HC42ypr4/1rmvTbKvvmK6lqtIfnHINgv2w7VRb2rb7V7Uyw1y8d2f4+2gyNWZfOW3ESVLQDmaR4KUmyXGo4'
    b'ubA43r5UJGAe7w5HVT1ZS6vYgvH43r/mAeWvv9AaO/tFDA6X91stNNALWt6wo5t10Jt1YX550R3ENMPxVp0RpgDDdWbZK+8/wP1v'
    b'Czo8r74/c0J7JI4IrXIzdEOkb3AuLS3xblX/4lM/OeHAYRR3pi1ofTKzR5q3xH22IqeeMcJWpcmQrHmrp7jqvyUGJSaIlYU6NSvW'
    b'1/vz3y13syBqx7rv/cHI0k4ioEmvBC+ggwXjGDzl4n2hllvqfUGNl7v82Gcvv/1zB0/5YOClrmb3DwUo2wOPi7SynAnTAo8WpEW1'
    b'E6Y/gnICp8z94RGiyFuAZo7HugcsCxiH6Va+lg98w5yXjly2JxqPv55I8gQjteRk1zcEdtgqVjBsq0UdimfjYoDQ1n0VFe1rdzFD'
    b'0LGSG6vtEM+Wf2x4Y3zg6hCZ5cyPLdpl9uenkOZHtmEscY8ODwi2HkrD7Ecmp92tXCrYo/7IlEBqkTQlxphujcdDl5mmV8ZsGQ3l'
    b'XTZ0HZm62FJ27xSe+cEKMxsiC6Hw4+tWD5prPiWT6/er5ClrSsjAIFNnOUQ9mTkyRaLzdiJvfl3oryPuf+GI+4/ONM+BXkfirzPu'
    b'BzvjIoxZAV7DO8ZS2nrwSPLKmNkaTbfx1vu4X/pQfIelDNQ+rpYRU9IkGJgy9IqJlFXFtnDC/41YTw/PYyxawouOnC3RFqEIQ1vE'
    b'EmKaRKBD5tbtsAg+IP8e1RGsM1gBjePgVyD6FYh+BaKfMRB1qU57aa4WpS3O3sPUsNAF7Z4ggiOyTNnq+OUoeoBAoOwdIAPkFfx8'
    b'8ySISZ3dSg+NFG0S/E/x8tbagKZFIgcg6zN60ARR9o8HybPDmQDOhG1asZZi0+JyjfppPJGJ1QrD8oiT9K/wrgyvYHqLuI7NjIWD'
    b'yRCv8RUsnhEYR8ZIzd2sGtOxrklNfHAX9MJtWVkPLj1T97zz43G2Q3lkUsyyteokgzCBA0BO/RGCQ/SfifDM2XpuACsnfL5XFoeI'
    b'hXkfFpJV05dfesxbGPTB6RSPWQMuuoGvEmjWUOzZYL1qLG968MBU4iwhCbZ3tRL6ZW8WpxznBdDCX0jpe8PygMnl0JqvVle5sMz2'
    b'HMwxn6gZsfg7PQAPA3365vNC3hxmxafvkZCeBe9lxmQeSCcQHEUce3HUJ1Sf+0P/F0Qh6F5vR7Yuq2jv+goBK4vswJBVMGj2rxP7'
    b'8F+d0n+FC68fuHBWwHuf9NTfDQt//lGf9A/YIyz4kR6vsGK3ENkDfgBIxAq15LbY0hesxG+n859r+Fz21Pevr7VPdZsD/D7sUN2R'
    b'LJZmYZxpe+k5AbbK2ke6S/aIts5ctn9bAii7CJ95b0vY7I9t9wHSRQA+ofug5Yo/ssbPjniyI/kb3iirrv0fwZ9P/UQ/n/4F/Nzb'
    b'PwE/XyQwL/wfIYEDJ1z/wb+C7358WSH19eAmFXkm3qCE4OmVfmOq0p3eYxsAxGgnTuwwYZ7If0VtvzmnOokjMEN/bPb74FC7T+cO'
    b'2gf25pf3u/FSxGi1Fm8lCGdq6YXt+DvYWuFcyzB/CrvXEj1ZaXoU7+2AnADKQ/en+qjP9sfEdKYFrcVSoLVbd5Dibp8/vxEQJzNj'
    b'6M+lFCAI2BF50O1D7RRb35Yf3F1Ue2xs4M+0yzwGHNsN9YlC40gk267S3SKq3OQfTfjLdZs8trB8907Nb+1T8YH2Z4LTTCdTfCE+'
    b'4vDtVAmnLc9ILF7SkaqOqrALZubaRs9Twq52+X6FijltWT7p7s2cgbGeh05Z11uo6tUNMkHK2UfCi9NCwJWZy4N43f2i7VkNEGUq'
    b'pjbEJqbKzhkUKLOId6E/d4SSBZ36ZGL89qVTI/D2Wt6Gw0nKwokYS18ZQlaixdCzkb88AUDCqRo8ic/wWBvYcawAvxxRKu39DGco'
    b'2bkMPqgHPwoz+WMRZDpAdQPPsKBgy0Pv127u4N1xnEOyCT4A/ZdPhEEqknu2eclhAv5Wp/Rt1lzzYxS72rnYDtstuqo7ydofqk+o'
    b'8bFzmOW7X9QGLCsE+kl7bEZSGBM7909hyyKFrb4WL8ZisoW14tFnM6KygF4DNwwSC6z8Lj4hP/Lyeyx0TC8uVE1QB1fPJUuz27dK'
    b'1jKB7ZgAgDKvX7nRp6zlx9ZkXzkqWbjQhUFtjfBiqQiYzRVCqDSteTfOjkWEho/aPku1m8eLDex9LMKyQZA1r8a2JGjwzj5OY9mi'
    b'EJDHBwxzy0wdqJHOzS0xeGC8u8YyBaeEDbx3FyymW9lK2Dj7DR+6h98YHdNp68KrCAqAhfVO7vqBI3TgBWEu2pvuemghsAMJDhCv'
    b'EoctVzgYs34kbp2JnbyixyIsbiz2zBlbjCR7WE5e4sVW9ybvETWAOtke8CKnyLp8gD5zpcYiq1ehSHd5pQX29D2gPcRZT9NRSrdL'
    b'7dXR/BwKm95Cf0LKSPN/MA0njMDlTL09p9ChUITJcBtjltxmvjpbeZ3fw9mldVIhWi3Ss8aywIONT6x+hu+yeowohPsvU9Dpj2QT'
    b'W6cj2nkiQkAGyNEi+tuPfwkjPQgXQA4X+UIszyFIcvDL3VBvHLKTEm/VzhMQInroCuXriLETZwwZgdUwNPD9khj9yw54+SVpEsMg'
    b'5Mngp8PvSa4MTOoxdBeOXaywQujNjJcjH2j8gABuJjTk6m5wj+Ei5OKaYhdyz4YVEPHFsvZCTyI2mJ0AVJ0e+BiGE/OPU0O3CLsA'
    b'YeuJq2dQDs452lK0RxiWN5+ec/Xudbjdf5urh7hjx4LFlBejyb7xL/KYokyFD1NBO0Ij4RuOorRC6okdVy2Sdsywe6qpnmbhxY7l'
    b'mndnmwff7pZvp8pmzgcpW3hgTMmDw4VVFR7RczlrTPf3gPO3A2HlHQ7SihkImqLz/dh1HAq9V9QoJ3gTZ+iUfkpgTxs4Qsh6fg9U'
    b'bsx6gjENERexkzymbZsRrYYn6FNqq8TuseKW0D+o8hf3HWEHRcf6WkkSd2gbYDZnxxxMyrErtXe48/7slCOXcZw+twOmUe53T4SN'
    b'+shD3Bb6K0VbJ5afxQmsVNeTx5kFkWo5lxO4LSjR4tqwSjJUWJBTTuUb2p7N6uEcvoVDtrUzvUBiwdnlIifjb0iPv1dhxTzrk8Ki'
    b'KPhrvcj9ycesEBwfUJy3g7PE1YirBXgLFDM3C85llg+elmfvo/GiB6OpzW7hquhs0162vXSaW3P70rDHOc+K7nSV1u5qil838q24'
    b'tknbaqxkOT2wuuFXxM60fIUj2C3W6P8yVSPjy8hn1RfAvIh8zNAswjopprz/+C3kmqcklriQaXUPcoQM20cFlYIMGbMoSbkxbnOA'
    b'O7mPGEHqQAyIoMuWK1g/jnhlHDHwNry7JhUQHXu+JvVY7B0/TcamnzwjS8JZrqP5PFfiH+psJ5gNnoSlAysCAMIN4etGsYIqzBOs'
    b'xgl9gMh+XBcJCPEhG4DJ5Dd2cG07Gbr5L0sZ25OhDTqnXc1wfgmXbaEVA1YfRlINDdnzlTxgK3kiS+DDDhTa6B5u2wpRwE74Mt0E'
    b'iHC/4T/N3C/w0WCixnlDLsVV+AVbWrcCRsiLABgk8z9/D6vB0amxAuCmihCbkWzKxj5PGagxvMmdu8hyiw5v8x+4wFu09ySh0SI8'
    b'Pgqg9cdb3v4ArWaz0Aot6UmGxAP7ZEVutjQGpod0ok0F/+DAIX4TxXMGqECr9jKFI4yGGDIv9El88CvQ47KD9cmGJrI0cl6OcgSJ'
    b'KKYpMfcv9JrogbfyA3R4/h2py/ohdbnXp3gGbYR3JUtMoq+QZUZp++9sm1VAms6w+2YhEDkHB9BiTkiLv7umD6TEbsXRdkY9R3RR'
    b'uaIzV9677O095ivYzkjlKBGtRow7t5BNiCszV8cbIsU+hYzATvYVbYECMdEqmRmt0krBhRv0GxzYswJo35WCOTo+lBrPDlgoIQKS'
    b'9+MN2X/w1DgsC1zibL7YQUIO/1JjKcXXoD3YhS7SjMODrBe2ZAA8vtEeLXxacjk3zewn2keVcI7UUgJPNhGxluc9MrjxJN938bBO'
    b'vhKwj6kieZPcOWjVkrr6OJ8LwDSNgOqqLLb5O/js7rMJWCjAMYIKQleP1j9Bdf8J44Sy/6ZxAh/83zZOeJsf0HR/Gy58x3HC+/xA'
    b'YeY1XfhLxgmMTf7OccK/eZ59HGBMVd/Ot+97nu3P88v5d6/z7b/iPNNu/WvOs7cDTPoAr+PtO55n7wdY/QRcfr/zrMy/7jx7P8A4'
    b'oN+Ot3/7PHsOr+YJM/E97P2HMCcbkpEKTfUQhbBtIY4o6pbfceC3nPBqr3XRZvfeELUaGEsvrIcGg6str9SaRqyqLWqKONt7GK26'
    b'rKc9CZowm7mID/99caO/42sQLMP9g3c/2sMKrRr0R4a3pYAwPmfAQ5zhhf4gfmjnVI1rOcxTrIwZcTHCWsIRcP0/+pik6wwAHYMJ'
    b'HkjyHKfU3uOC3v7s3ea20CJCrA7818c8nEnCaPovD4WBAU/ItZ/tkiwvYdQWXWriNzCf2Z3PzyVtfMlLtJIa9Pz3b3CJY0Ics/LY'
    b'SfEAtF4fk7GEH/TUyC4OPR5vFdtyRDXVSrvxJOaDVqEdnnHJldaJFfcrpNUs4I5Fl1p4jKP3Y1c8XDHFyqcDZrqefOi2quyZh2lO'
    b'wyiBaGWHsUtDdtgXeufNeV1aFA1VM4t4/S4LHuVGMcqnVrCLDtOFdl7yIL/vHmFZvy75N3c8/o87/vPusZ3f3CNms0/mdzQUWdJ+'
    b'j0xg4WmVuMcigJkdStvvar86gn5J8/n4DjPFj+90Kad8fme8/5krHGjHS4CJ7AaR/QlBmQVQpzl/jyuwQ+7Aviv52Kq9IieacUEI'
    b'mTBny9BQUasZzqjU86GdMi2Ij7yW1x/0WMm1ZGZw+Ec7afyd2Ctaamo8ESzgfj+zOsiQi0E9GSWrUX/n83mLtEMTlWhHLSQ8Rned'
    b'ZisobOkNnZQxJ7b3bP831n0qllpP2i/5ogZzeBpiHiW4kMnhT1fm5IWgWoEIxX7rlbYV5/rY9jfL9FEVHAU7ZACqrcR5FUSEdmg8'
    b'Fp1KKDA5iFMPA8HOLbH9vAaLdERcryF0DRAGGh3NVwrT4jHY5qGyWd6AAgKGKhpvPwlhthNOjanOKN7Brraq08jaVlPXCECtOHTT'
    b'htCV1Z8kV91cpPZxFV14WrYgl+qe2JftkR6X83a05hppgZ0iapS2KVwm8iivh21J+qngRdw40Rcikg49zLk6OiFIljjtlthkf5DU'
    b'bo6XXsR3ehDjJ3oQ+LR/PAiBOWbW6Ey6mWZFHoF40XTFE05K2CWWa4/cFpYB2D+WlnfQCwKHrZZcoqLLIlpc83qRggEwmwcl2gHH'
    b'fsOzRx2Ur095Ez+wu2c6UnoqJdeF3uAM42vGAiH8PlStiWfRAvzSoC3X42MjiBPIoE8fSzURYN6/QeCh/R11q14NCgXFUSzANAlL'
    b'VI6u6/5wPIGe3vkSNsZydq83YZJoKk3v//cr+/uV/f3vZH8jmjRq59g57oAlGGeoPGC+6N1Auxn7hFPqPzz5ZTH0LqfMe/lNKlBm'
    b'/s+Ka5y/Gbn+StZ+JWu/krWfLVn7laP8ylF+5Sh/R47yo53fv1KKXynFr5Ti96cUv07Sv+MkDTcqBF9trfkLRoIemcm0fjrgHXqL'
    b'e7IDj7nY8iOhSZlrCpsWBkP2TOEolPRJAwwNJ8K/MSXdWWEp5bawRFIS2iujRkEZza7AQ1snGo2CjuiXwz/xhYQ23PaSw21r9QF7'
    b'2cINZws6v8N4ScTq5zg/OIpWhMMUCkf9/HcrT7/ZEQxcYLwnDz00e2cT4zTGhlBXW8h3gHtAtK+71UEVoXn4qC2WsWyNuuMmRv38'
    b'dz54yWGurB+Lo22hJeHy39wiIGzJihTiXV3botp0psao7/8AzYNTCKM5rXGLrbwurSU92F6QTPdvoJdqa8FpCl//1R6Q3V+AXDt8'
    b'bDQWX/DT//SS571kFAnfLvLzDr7jJe/PS5YpY4oJVuCKsawgyjwPUkGuHojALB4aV1Lh/WvUyx7JoK9Y0FWUo+mDel0UCza8EBoc'
    b'asuNG+6PJUoe9MbZM3u+HdtBXcQzsmAq4ZQfi0fI5feo9cSO6I6PqpqxQX9wwvgIigLihvoBNtv7D3TJWA7YAOVzGI12rQ/qyaUt'
    b'njkHswtfCdNguyiOnB8ssfJYADuwo0SBlQfgU4nNoqlrP9Pi/UlaEZX3FU8H8cUBDWvEK0OJGMVyPzzO+XYsglpYHTvMqpttQ4u5'
    b'ITpeUXKA2+/8MPl6bOh49YVu+PfuZn7ezfw77mZ/uZvny93o2H560lfk8RGIEPivwGGXzhXWLUnIhnqUFlhvXxMQgYUPR1axblmR'
    b'0wJRbruq7mI44jV316i4jt6FbCklDmHOjq3yWT0obvTzyvlsxQVwalZCrtf+9sdxyjvub8KTs2uDCHM8w+xi0+EicnxzSymRdsGa'
    b'n+mc0GTaK638E4qo/zNY9n/OEW3fpLjUytUKh8JAOhHWc5WjvJWQPjjQbKwS9bRvSGka253tatsbXQyA9U+QAGwZfMMEB23Ck35s'
    b'n9+oGN6CJKkrnM/6l2/okaMAGkYPCnB2wWhgRMSbn9fZJtqwoBYfl7pvc3z9xvnyR7n2CWq8RNq70VQEE4556Wc7Sr6NTbTooCRa'
    b'FMf7rmZEwo5oOTelTVvslNsuNNmp3kl2VLfZeiQHAH8U5/N50FoP7RcsMEBjnsAJ8zKtuBjdyVo4LdBKcK0Jnu3H1/ZordSxj8Wc'
    b'Qd+oMnOAXl6jx4V/0EhKiNYSDL1RosFlYWTBjI31Or/cGfDRs6yOsfL9xZxtx3cqTQHbWx7wv0Ey6yDow+mHhsY5kS5ZdrmPm8jx'
    b'Mq1G6nbPoZPZcCHdTiMmvA+cIcr2pz3q+y+jl6ZjY47p8wBLyxW7qsu2j/359SQUTY6m7vhFGbLala8WIErW8ECf18KUp8AVOrlV'
    b'KzV89niKrWht7Z0ugmXJzLS7dRFPtnZsG4/PC1jVHXvgZzusUWv2oDtSHRbHmq0bbOQe7s7UpDv09jveKYSBvttLa688njaOKXLP'
    b'cUZVC6G2na69AwEkb582eXTQDBnhoYinOG6FNWshW1KA3uKJF0FZiy8LHYCkxyWcIsF4WkDD9iWPEDtSrLKLEcvEWhLCL2rusXDd'
    b'TmGHc7NQkrCForiyJ74tBlIT+MpTLSVU5nY7J/kjYv1mi+8VNizc7lOixiT3+rjpZqk0ckjdW1mQZojtlqjAK4zna9sPBeARpywi'
    b'EwtlwVf34/EWH6JLh3MjQoIltrTpYhHB2QAabXExq7hHCfReI3uAnero8RrHHvIWKT7Ygmx227urqRB0k8369Ts8NtbtM4LUSMN6'
    b'CMH9Or0GVqNjzHwmn9clkWvtjt3W23G2gqcHMLZVf02U+B3rlFHXLVQRv4mzAjlqK1V3nLR0GSyuu9mknMaw/2juDc0us2Oy2rMN'
    b'fDjClR/f0Elhx5P9h8dwnRTv37AXiNT+gVH+ykJlVj3vmsBj23KVm6osfAZ92KgA97oFrRA7mu1Pevyc48vXR943CISPN/Y6+NXy'
    b'eP8JqWlIiUH9soTmsV+uNzlZWLW5ATKgr8JZrAOJ54ez2uPxkwViFZOFAOCm/kDVoenRsGALA8LFIP1EYGNhUzg65Zqe58DIoDqs'
    b'2t6ERAY4DZQZV2oFvGRodDiFkcIbhy4HLysUSrv7RE+qCgj62P5v9/QmFB/EMJ8IhbaLJ87QXhpIWQIPRiJqz7dyyNbtaDrxGt4f'
    b'DBZbUHEX/qcRBytjY8mcKoG0rNXWCgdyiYRyIuq54vBRnLRwiEL8F5PBvuJER84LQ9aU1MR10b5X4myVuvyDbsCJGEmHZu0W9sHu'
    b'G20rvHtSUAXYxVkGMO2JFf3lO3adnKbYP4w8sReTrnC55HF+fkPniKC19W7phQhHay/TeHiwyJIrQ9UpbfGYZpwveg6Wz2/Q2Gys'
    b'6lWyYf7xN7r8d1Cks6dSbjbknTQIi3DKL/USNnnffUX3Ct46tgOhKmLHDGZ0EQXxwJ2uX6AlDmZ8OwJa50yn57Z2rnCZYR5fzyxw'
    b'EvPlGgFa3/tISCQYp5C7exhzqAVjdY2tIadsWhEy4exjVz9DZBsvcsQ9ahK2IYEy3AsLUVvLuA5tPxgrAqgYd6FGsm92S3o7t59b'
    b'D4B5uQA++X5xDR2nRvbLPUqvlwQypo5MENvKQ18tg7cnKMWMw0W6fo1tkm/0czFfUuB4aFahdODWS7ZdMaJ2k1C9IRRuP35ASeCg'
    b'7e3110NxrjjpbsRdurTkb9z63VBY49yDEAL5EzRojm76rqnFaGe75eoBbMXhHaZyJHfA/hFHjHYVAPFH1XuUZ+pBuRMiQsOyXKfR'
    b'FokFNngYAp4IcXSJMbD066zoj9iZT4IU7C3IHnweeyoIasx5Njcfe1k+6Zu94FKAsIO37TdcHjx7ol/NoCBvEkqDXRfLL6yTnfYE'
    b'edZfEqLJ9uvlzTp50MRlBpA5JF1X7NsdCCPNPDvMrNJxq1iONw4bPLDcznl8k4LTXlF4NxHJJniWfTP298ffpmtbjIJ2YYRSdI8G'
    b'xkYnQqmtyjVXFKmdBrHUJmJe0BW0mHmflWsBQ1VsSPorCQ29yQpPa8zk9TNxKyU49+T9dv5Y7FtZKEHKLmExRqHENMSt+KiU8GJI'
    b'owyiw9g6edTIHniu+vmoB8riUFt0n1licXDwYiQX1mtFQ1H20ZMSRRiCTJXAqfNoNZetlBOmThYBVrECDZ5vjbi/IKZZSeJO6Gwu'
    b'2lx4zXnUR3NmWuETyhdaCvj7PTFjtaBA/W+B6a0FP6B5DDfj4C1+PigplloKY9n8k5kJ1ifYsLi5gS3AAWkIH9ARm76otzAjmX3c'
    b'9bDKeU/foGlg92Evf5/c9QMC+AzoQhdWiqFg+WicSaS6pXhj5VwMjY+CJgP6PifbCXbZ0IYiRUTWGhZLNBHtDg8D9KijH/eexEpv'
    b'ZpK4kEbDhL5lwP34RkE9jVZfyVINNiJtxpIH6uc3VPIeFMo8TeJAtSDCJLiH2MT8vGw9fstbiVQ+kZ/j6zeOWEGWKjyeiR4qZ4TA'
    b'iU3+6OyPvKWLPazbcP5D2ihoVXY0YBr2PNndt918JGSWDrcLf7GTGQmjHG9MMXNY/CXS2ago7F9RT2gOfbMdQ8JIhpilMMc9VZsu'
    b'2jbM2ZrBzfT0swd1cLDwKccDYuY0hm7KBqt4X4jZokWuSAo6T15k3p1rMitEysApvHrDzOAt73IjL2VNWBid4mx3hdLP75Cm4mq8'
    b'wnQeLwwNYtdJ4I7E2/ER9ZSz8WgeVHjrPVPfnySvtAMP6j3m6VNjZbIkp7rSNEeOC/mqGnESjVL78Ug5F8c0BapbuoZjYSGxOrF5'
    b'Nq7U5Yz3UoEJTrBFUdg70ZkhWNGFS70azIuxEXXfsCbhnYdxQ5q2QZHbr8oLNaGL6WDeC5ho5joIwS/VwQM6mIUKRrzzlusYgJ6j'
    b'lGNKtv6xR2OnSk9lKos+20MelSmGiHgxpUwWJ+zA9yit8OzlQNZd/hdcCIxSpI4WcXU2iaXEynk0ikcVxsWvtLbYUScUXSqCKpYt'
    b'YgvUIxlDD+XgOnkjMZUwxNAekbhyTo1woVcktmwSAd0T6Zq9HYslxzecwkcBxrLdXJUjV2/UjtpTMjp8vhlqvqZMtET1wu9AB+3R'
    b'XnnchNtC5eMefG5/Y48LLcEIxRYCcNT0rOkRBshe6oi2t1bfZGoX1tdIVm9o2ychZJUtgmvg7VR4ES9Lb0syQMWG6rY9wjHd/a4C'
    b'Q8B5yamxKtYsuQoZLUJhw+1q5BQIySZGSAHVsVVAJ6E9GkeSv7Hb4e5mdw5vTbaR/t5kmGypBgNrHW2stSPiYPW9qzPZDi86KTXT'
    b'9KKWOf6dOxYP2tp0rFyMmMeFMhoS3p6xkfUNC0z2TH0/kcQc+vIBDak1mE0IiehB0PpHkwVL8kz20Rm0n2j+MWp3W2YPjCA0FUkY'
    b'HoJscxNy4hlqLStlPuSCwN60zTOza8sYHFr+yCMMrbSn7uh14UhKyt89K9YitCVM+2044olm4kRVxmM/i/LzLdrXWFzQ9ymxBHtj'
    b'+GdrIZcgFqD2SDwqsAQxALNDa0eVAF2cFzOc7M8arFKGO094y5Mpoj3Ic1RDTXrM1DrTHexYlwyPZDf51l06oRw68TX2Z+kdS3q9'
    b'xXcRc6n1jHSpRJvKNnYEPOUs26WPNAGE9A7uIzyWKzcyXM5Nkjkd2vkY4YCOGo9VR7u3dIKrB2WW+rKn4mmfOFtdLMoC9XR77yK1'
    b'P7t46vQMX6jhoZmovEQLkJEjKLkS661Nqp01nigyFtOHEjg41RQHvSULT9kQ+/xGpS6xM9Yua2d/f0iECuhDFpP2/KW5kEvHyi9k'
    b'fHJQWzUPZIfNTG5sTaPF1/1XJGe3Nz5/8Sakhr+opb1kYEdS/sDRz8UEFM1+qGc4G8zI7I+OWEpIUdnvjKw5KoqxaKflQrK0fSyn'
    b'IHOW0mPc80MikhKrhmS47RZWSzpWb4Rg53q1IGg1y1A9Dk9qsTCPpkRiPBM+yEpKQdf4sa2mBPnLU30xKI2yJBdxrRmdNzuFtxAz'
    b'xWMa2oDqokZfgnm05fvdW2IYiNYuNamdEa0xQ5M/TSwnWjGrhQkry0nqVQzydyyn3s+UB2yPeEbfxV6wd2xYXwQaqi8XGiDR5dhe'
    b'2z2WNVxi/Dir28iwBHFQtHyzREIH2GdRPha3I1eXduIh8NRb6NKZq9NxlGrlY49NJ38kitr1NvcdMS2mvxbdeiRnaCYBS/WCibLW'
    b'NjPNzZXtwC8vkDeIbEmNB0Q825ig02fMJcntIwp7svyxVV7pKGePY6G6aJshix0QR10qv57vqYWv3DPK3oJEY1+hj0/da+mL5hhv'
    b'inbD5dLsQh7awr1np5euJwZusQQnUTKi75Q1MHCxneCKSqXm6CG0sB6sbb0zgCGt6uDhszSOyE4Tl37pK4DZm6e51SKAdU5m5DNL'
    b'BjBUigGZZQSzhPqhYPResM5Q3CTteXgvBd0AiwpN+reZkuELjCHnzJiGlgdCtSdX1BLIBGxTLCCcnR98x3ssmM9vFE2wLGbYAsmm'
    b'GaMDyDbelpejEf3hHpQdZvCWOKK95wUyZkIcRAyp7pHJtqbIC9VOYiXjXzuMym06f7wjfDcHpuK+tBfKWQ9KmCu0PdwylEmmx1sl'
    b'cmpINbcSIfIJrFJcx4xVx3aZwXbSoVppL1QH+ykUagQ727qxEBskq3FnecdRpmWDbUXAlF40WOCzRKJ57lTlu9XR7vFbRP8JT8AT'
    b'i+4A6/NooHGDrRhUkWO0z2eu5rfKmsPPvWzP/Mj56aejRhExrYNTsPPRFUB4NAc1W6y+YwkOxuklNI/YXwcJ1uU2LJpGdMYrCFNm'
    b'jKMzTtMij0y6Q9Axzl1e7Aqe9snlBY7JbbZzJv7xjQLvFXmjnhl+A8GwlsMrWVxKLZ7tM0AWF4ARQcwTEoK14irxdUM0l9rm1ItG'
    b'+HzsU9KgIGzGXVmseUQIY2XZHkH4vEX/fcr8yj7UEwyPZ7aySshzs9ImXrfNm8AsLLzOLBg55P7h0CPRdiN01hXJiPpb2cRTa62U'
    b'N45JDdnAjsH43Fl6VuDC9tSiS2c/JgxRrCJ0K8HtxphKhl/P7gkMY/wIzjdaDn0jPdsdrjOxoWWsYK8gWg6MBiDVeR1O7uYChT6X'
    b'kS6pHIAR2E2RY7RXnn2eWHgUo9IlnCmHx1GNt8uIhSZsCV3oJxbamOqnrd2zFhhAaotDxhSTbK8cDpzs63MVT88uUyWlnxjdxyIi'
    b'6D2IFs5o3VrdCAGi7mxJ2LoH9lFCjHGoL40uTowm55fnjmyOLSPKvOwC2pO3ksSb36yiIwzf8Qkhi4bOGVHSexIcgk9XERMtPxDs'
    b'gNAtO9nZ+cch2pbOk8ci0mA0fWr2QdCPorXyyvrtRgBse/uBc7ErYWrnDdnXvEHYUW0CKuCpGhk1GtEJBEH/Zl8chYIhXnge3iQ5'
    b'S+aUBAIruuV90OcdifLy27wTI7sPncNPjIysfEUJcrUS6w3pG6QhvXwXwGaAwHmyVJj2lgEO9zhqNRmxzz3pmi12DGI4KSZpKRT9'
    b'rGja0XWgltfUK5M5GUA/blag2uCQuZwz82DtkhM9LbS1Vf/T57yRUGjivQKeqUkUlk+Pj0yrLA9I4+KsUjlhOQa+P97WfMqXbzR8'
    b'rB5h4ULSFd189b5LTdz1l/cDRc4e3oxuSHc3xQ50zxFj8pFWClF79qErrShOqdvrmGeGn7NWYJOzYR6ygLtP5w94IqYJmeUYSK3n'
    b'dBfVdUTr+9e29IgxvPAr2xudQKgf5qU7sAj0t6x0Pn7wNLpp0ERmBjhYLNuRzD6yxHEjZ5QD1e0VI3QWDOTi7QmQpLotVhHrM9VH'
    b'd9+ilTf/dQwCPVrB4NDECiMlglFO6fU3Tok0nXBF35+RQ3bCSK/w7x7ZVrW0l2LahbE4J8EjqxNWLi7vKfRQWnlNLt++oSmF1ST0'
    b'vSPkVXgBz3GDTaVlgwFLKSWrT4w9rEiPqEgwV91do5smqKmApDGOEnZxAgMbNedVX97FRCCOoqZ6rrelBgfL6B6VdjoQFVYEuaqp'
    b'bU/ZPeW+R23nXGAIlamvFydlg/YZJ1iXGiMohx7QKdCpHLTkxq/Rd3OgMowPPD6eEHztkspPPIz9FjZx/jzsc4+2cOb8FpqZwMey'
    b'ghjSYBQGD88qGwaSO0sA+xi1oz2wWS6FYKC7m9KyfQ4g58dHvBrzIcz+BC0DOWiS/6oM7c62LIe2GtQnkCpDH/GZfM6BiVlfGsh3'
    b'9+gsGlriV9JruxMA/r36qmFt4mO3sAVrGbkeum7kqLE2iUq2AxwPGTUm0mGuLK6G2Mc3NDs9siGIldhJ6apr5To4DP+sJ6R1NVSn'
    b'90lH4YmVZxmCmIs3kH28Gjra5KoIPLdYd6CCZLagxXvAFtEYiES+YptR8ARz65eH4aY9qwfXkUz9n74TJs26q2K11EDm0+LGvA31'
    b'gcz9l/pBkfRppNCA4u0cv9lp2LeW29WWewIxvyyZPiTtoTENTMfqn5lLcYDVt8CRlQDEpeJ2dV0Sd+Jd9gSnbdqY7ljIQauBJzlh'
    b'9HUBjU6y2p6IP/uDbNoaPRCaddRf7UQTBI87S0x2SYF57TH7PS/qWZCDfuvTvfJRrCRftR/zMbtXrWhsk7rd1i+uNsMbc6paj8SP'
    b'a311foU3prkyIlxO1bCx8Dk8G/bF4A+fXJOEgCNyb03szud3KCQANLZzc0JLxpdWWa5LO/lA47ojjtblFv0j/gS8b+atVm6sG/++'
    b'vKgmowQq6nZBaPhXNmDA3i57+KBjCRtlciI+gLYghdjy0B12nRA4skMn6w9wmjVXK6U/KKA8dgdODxYmZ8ZFAIro1fuImZmDHY0W'
    b'h07J9YmzXRd17A4dZmqhWs4/sbnwvA+uLc2pbI84gimBdRSPKgwSEWwZvtUqCQwomnQAhsgWHVPNg6hHjB3OBhr5nMTGcSaLcBjY'
    b'APp3tkweB55MbV5MGCOll9MLTU+iVL1jh41NchQFmlk9VHndhy7K9OTsZ9ldvz0UhAnAQbd7dk+519weygBRevDCuLWH3TcNkJ19'
    b'OzYG+NKb6/H7m2IiwWdF0KaNB1IuYE5J21/bIfEao9LSth10EqxE2mCLIqoW0k4cMh43FyMhtHsiVW8+e/G4+fGilGLDYAyjbZ3P'
    b'ZJH2I9mZs+eDac5zaw7LB5F+9+ChSYOfz9PBRQTGMiATzXObIkuAf29Bs/SojaocJSMnHAN6sXN+mDxYGgaI+czMEe1S5qav+lUi'
    b'dobP0ITkir9TWD3RxbH32wKr0hhF8igiSYQ1U7bbECkzxr9iJ7y3N/hP84LWO602y9hOAJu2BIzbSti6/C7kluoLdIlIHHFtijBH'
    b'qdi8zDgaIQIr8QSBMthebE8XSh3mVJdnecan2Cn5/hSG95mFndzh7s3ytcBDIuXUTs1gBSBdr1jKFMAqqrOfW4dUcJzunFnd8Qpy'
    b'MC3hWIl2qrDVVmaeWPZo5NyyDoGvamdhyRZyPYxlQ/5XkRV5XyJCdgSZHpfISzyxtPQM51BH4aChTZOnOj9NOOfP1ze/Ad0sNdo8'
    b'rFO8xO346fN2XMjWYOi9imduve5MJBfPvEY8pK/w2MYtocugSllcgtbKrZSHq47cA51tjsfSq4P8iD5hCxjuqeVoO7swU/2B+QaW'
    b'stXjWCYYsYtUwVnAhEg6NDzGAIPMpvlfTdIELcNB0vhcZF3V0xgXWYcSSkDJHVmHSEP37iEJJfFmW4gtMUR7PAx4oqeACZ4dV6Ke'
    b'Q38qEstqzz53cAvE+/FaUBHUgjpDQ59xefVjuTk2f9mFRrHcvtzp/IdGBRwvunCxCHE+fORukcVv0bQEwdqcun75DlkmU4wdCA9V'
    b'PAdbpeFTea94Dl+vek90RBjoFiZCr0ioeZfs8uCgx6pYFy7w5T3S1mFo3vw0U5t5U4Xd9b9FqRlom/s8TOAu3LDtSL3JJx5wNEdz'
    b'bVb7YcnIPy8sF1m00yaJqUw3Fu2fXJ0WlMXxbc8L19cRWV9vjecWMiKDFOSJ0a+Qu1BZ25OcdXtSjSliRktEyI8334UCHXTY/JN0'
    b'oBNZnHU35GiBgd10UKzIA5UBwfIUnxN9MkmdvvrAAmPezF47gQW2KuzkUIHjXBNOKXTF6sTKqK3+BNiXTv2C154zt/GNdBB6jVfR'
    b'9G3WkrBKzUK84OxCVhRQ0kMWRf7WR47UaPs1POrCnQ/ApYwA5rw48YZts+WSlyNXoCywji6xA71tTped/Uein335qoEmIKlQshBu'
    b'HHHpVTJC0i+w4/1xdWyV3pZBHRKjFmsXfx+LTnnUf3mFmjpA2bTDucRKRReawa5ziAVsGTL/nC9gywAl5c1y1qXYAcdRFxTfRYyS'
    b'p65x4afoKVEyRvVdQfTa0q7ZXrRzktOuXbVwu2uvxh/t6Z3GpdA8H91khNCBpABmhpFlDlqj8Yen8HEYNz/RbQQbt9i8kWZKw8lW'
    b'oEshEEQnoJI97yFuT9Mti+IUt3/BsnS5MZuOcZTcocq26G/bAY5jVNijyvfs0Mef6YoEYYP+YM05Cw5RiCm8OkrU372ssV/ghI2V'
    b'VXnFWSvY7BGHV98jE3lSwWSpa/xJ+wb/sZy+DNGzz+NtSouzolTgornviJmmhR5JpKZq11vQe2L2zjLjQ+gkPbHeaW0cMMkBbChf'
    b'vwN/g75tcXgTMYf6/vDplyLy5WXWbxiMkyn776wi2IcLqNyyiHY3VNGeZVGXn4W3FpSKTi21NjNsgn0gMdsJVSjg4o/8myJubo4A'
    b'e2+z3lMdM5+ZHsOq06tnmXLn0LYKssQD25hewm1Fyq/niTkx580VGQRTyAZ+ZhZCDDRP9CYh6kHlGvDiYvpih8+Dq56TyiikWvHW'
    b'VjSOyEegzToQD8wnOCC6dON6p8JPKOmzt4i5gA0TnjXxQ+NMvlX7gbYEqXlFGwkwrGrcnMgUIV/seF07m5744t02n3LPbluRdzdy'
    b'StMQrmiExgTuYzYCeKDk/JnlSVgfidCqen/bR+csR8pTi0+zj8xPmd5i3OYYb+Wfn98RnWixTwN4470z25JZlEMJXYxTi9vlqbQn'
    b'2bJH6aVftDbf363AOZaP2oK6OSjH78GlI85xCNr2uO3vXlgWPR0I23dAY4tTxrorJ314dA3gMi0WKK/HygfvQwiJWkmQRhuvOn14'
    b'nU4Tq9q2O4FARpDI0koX8heO4YEv7w1AW59Y20teM7JQSx7gHGYW2tUgeK5WTUNF4tBViD7SQsishYyEBiHk8HPec53HTil3Ah8I'
    b'5aFhZazbPa5+scj/VrTcK8Z4D1o+uSJBDrNOfeylBVihhdRyS3mODREpHQ6oopSB6glUsRfzMpadQd8jFeWE2GDYsxN/LC3G9LHd'
    b'Wt2uC1Z8DaKY+0JugPErMwISfc68HpBAdgzUX3tWl1gkBUHY3TuXJLjKGdwQW5J2DZTzFxtm+ZCFqeZ/kgjKqfLIU/biHT7epWZf'
    b'KDs9SREofigg5VAvc2ja64bedalDsjqNVw7bYQDmpkyM9Wk/hYZMXQmcJryOXsrINidNCrKGkaxbAP80D9+lQeoIWrN9fIvpbqcp'
    b'K/BaS7aRBbQucnGMcuhq7edk2mnR1l5ILE/c0UEcpwwfk61CBA2gNBBJ2/l+orA6GcaCkHrmRa+intO8UWWrs1fMwAWcCdPGjiqW'
    b'W/pqsdrSJe9qWbbju8yGzuk1SCnGaTNrJrorD0j+PLoL1znxUMlQiakc0MwzX1hD6H3o9USkhOJKAD77dpngRVVHjrBQF96AuwcX'
    b'VNgKPgSP0dtSYgi3vT+rg5x4Z8+z5ESxYyBo6/rclugZwurkItS4lqFvvRNGmFU11qD6nx8vEPUWAkD4rmq8Ay785JEN2HzhWXxZ'
    b'LMhA1P6CTstjsCeMi39Hpnef28YEgdNXCABI0QNCH5G5vUCroJ5PfVN1e9wrmOYe1r4nGu2LjjZeTtnIRNB4PnF+dwYAx9UxuhDr'
    b'smy+sle0RPEozrIHqg0exzH2ARoNcmGvROov0gemDonUx6G8RrxeiMBwvjiSX8hXRrrM5eL0hvUnMGy2jeT4O6Bk3Hk2bQNbtCf7'
    b'RuwCy3eC2q6JJQiL9qy1L7EYv8zHb8Qn3LgtMXibsSJRBBgzeKyKi5h4Y3l6E0UrOI7MiL0QJgp+fof2KeN85pZZGHEi7RrIaJrw'
    b'HSTOclCEwGPU2wgDXL6lbQRbD35pYlt9vEOYZlbj6HOyQi+0uMgU+y18bN8XUMeJDNMRa6vmdj1ZQ8zFTs65Zer2RCRT19MV8NZt'
    b'uE9gQVayZ6CUBRq2v0kpwSUdy+X1UlprKFywAZxyRx29nxMKLczrmCVHD4lccdZsslu6s7MixzEeK+eYRtrm4F1FVmk70O5sRU5J'
    b'ylD4f9G5hE8YomFTOg0F5dP0dUZvwJVOZR/dZXQdEyEAS0FrZXR+BKGqJdm5+EfHQEluyvZcSMSTmUcoLtk3Ik+i/e1u6z4YIm6G'
    b'4ZpamRyFvbwQFqfcrju1jSWeJEIrluc84iqtK6yHIOvjExYFQ8huSVEHrC08kcOSfJxuP94DVPZgh4tP37iQV/USn+wSfbwnNwGz'
    b'izrZIhpArmZ5yxslb3Ny5H0wK41mOKDDCqz3ZoxI8GzHFziMn5lGe4H4yXrKq5g5lmDt/nILDbvjDTdwXX0L9WNyfgNA7lyBKcae'
    b'LnUnrP4ggAVcbILciN0KAxBAZmi5kFuQyO2EipVQOuRLLUKKb1HTBLc/M3SWNoAuS/ZGlMwMOXB+rwnmt9dF2yFHiMhh7Z3wHLg3'
    b'7B7PUVkpW9baNbA3Gv4jO3XyJN2wNUrPgnc5/7bsC+NnQuSAKrW737+W1Al459vZOZi5Pj7+k80yxG7f8TRpmIYy/b7YQxUQPsdu'
    b'x+FxZGi5jt5fC5HM3iaz7qtWvdHy9aJ6SaSRqrtnP4f+f10zj1pIqjt0fukxLnucrmmog5ZpkbcYVCjbB6PDk1VIwUg45Ck6WOEC'
    b'4s3hJL0tpeDkqyeDm/hv0Yxk/1W3Jvyta+0vkcZfIo2/RBp/iTT+ZCKNv2QNf8ka/qyyhv+ZjuH+UCb84ZQLo8i/Mo1XQbV4U5Sf'
    b'PTOE7Lsg4sgaJDKkqwyJ0m/6qM5yvKikaDhXV1fhMQGpaI4p0FyT/KuHIAogwweeryMwJA3y8XWXWPsKoLg0YhoTKsvaglcgURNL'
    b'8U4AIYAvVxcQj0VGWNyBI9GDuVf/hyTt2vOuHPfvSdwxgFqd6nr/VRp3vyTtfp+kHbmFh1ZGSLXHCE0iI/PkANye13TKf8aII7zH'
    b'yQx7WYbPSDglfCxZAbeldzvQIjiCPiinEgoF52XLIlxJskrRgX0YACR1KStUgpCQUihhQlKXz5acu0MPbZRxhzfFidQ7e0SsWSuq'
    b'IlvDSVqA16iL0LiHGoeMyYtwOBk+rcf/Kq/hISFJXAfP/e1ReOw+cMDbc/rFztlWRcLlXJW1p5AovtXeUh3JGgiK+rRzeaSGzPMu'
    b'ZTdKOLxo4yal8JsEtACP+bHyCNmsQyIj1iB3qjMFV9WtwQgl31rfQAmW95eVR77/gSVSI5I7O4Z3Qy4zeBs4dEajEkKSlZuuzibV'
    b'LWozS6xLYidsdVimW9xLSTAeFEttdcx1xWFsPUH9aC2r6QGCo8c43FuEJELYKSWfFNYz0L6clFi2Ak81imTxS+HX2h21qy5KItTs'
    b'o64Y19HQsLfI7tVVgLAXjS/XDZLaSJ1ZbU91K+NvYEpQxPyOGeESmQ0YdvXdzXHDPHs86/i4j5afDHjgir2RjFsGaPDgT4QuKAHM'
    b'+NeTgDE7j3dxLTq1lPDfKRmdD1C/tnISN5bm/47SXJxicLwQGrxCagiwEiwu+qUXF/tzxQw6I8DGdzBC9EqxQFqPEx01j21IPrVA'
    b'FG7JGdoiP8crLO/6doHZXGZD7xixEqtdXsnW6KSvQSFni7O8DhIPOXiwU9juPlq2Et5DUCVAYw6QmSjcTE8Y8CgasKECkyyG3oY/'
    b'f6LNJsowqnCzuXSKg7nenjGvGDrQQNrtiVe8MTE5iFUkvsXOqyUEc44fMDQcVpWl2AGoaotpfbwbp0wn/Lail1id1o4IJdialalI'
    b'BXiApm0MvGBx0m9NXd9HT7EHqYS9RWmrNb3Yo1BIats5lV8T0cQaHRNhxiznY6CWcyWC+cNAIQGhdIikKnrjMyOkMYIjDv5ToDLc'
    b'Yl7AZNt5zPHzlKT5iT5TudULakLjqvTYnzyMCHMDV+RsWtBhpMdcwYv0Hnxwhj7UxiVkWEgXRW8e+wpEUYCmKIu64W9PUnOo4+Dg'
    b'3MzVlj0KdR5mFtGqkcjNkZJfQwjcnXh5gRyoqUKwS8sW6mB1PTXHMu0Q6anSMzlOKu40bUg1Uh1kf6OHuulmBH3b/SiDtSawkmT/'
    b'hkc5SfHQaKWb2L1Han9roU2T0Es0MArkuxjakPHhs9XszYzbCoWGtBxVyOuGPvkAcVsJVrebnnDakopmOdFBzrtkVO/KsNCLyjQJ'
    b'9shh8NXSpObLd6TUZMGnpoybSjJNI+vol20GPNoK6X5jNqNTpL3z1CayoIfmDBtpT1hiL+5EuUUZ8PTnwjU/njPvHTLe4H9XBnFy'
    b'Phor65bOszwa/7yrogdjDMkhO1gCtwugkpSShRRJNep5OM3FYYwKBgCrHBEiJUhLc95ZzKGz7zXb5iiGCHJCCQmbNQAW0Ir1DVUv'
    b'ogIGigGcI3xMID4r3nsVGpNMdedZbRUMwJ+e7x3ZJsqYmW9VcBLYASv3Obijhd6TFy90vkmJLMXpOc5jgTYYg+cOSWwD2S6beVRz'
    b'qbbwAoHbgVwjQBJjFlndARZZ+TeahAeQg+k3jFPN8ztX/O3jGXsbHGUVgFXxTgflP5S67EZB2ejQhsobXX651Ad//0GoL3Ym0sWB'
    b'eUE4GBlQkYhjzIbIs51oWVJYrDveFfRday+i72w3AvpAGMSVjKZkeRswlBlvE9WOA1QqdzFotoXo0g3ZtjQaGX6G7IHUjf3Ki29i'
    b'eQvxJVPqA2587JfkC8yM6imJwvP710WHjuXjjpDzrdlATTgoSNF4yigxRaOHuBWzrDIuO36hfN9DUB/cdJO+3WhZw3081Y6s8KSD'
    b'uq9CtG3+hvjUjHeqDiRSATfZskOqzdA1kqAfmtCHfndOKBDyRFPnvU487poGPs0KY+8YAUFFwyt2lZU9TdphPVXSQD2FfRWKQkjT'
    b'BOVH+TSaTU9PCvFB8NHe8YxTGAK7fVLN/Ylg07ND61NRGHEX0sTEwaHotnuIVQcw08LrLHd72jltmcjTnOKnDhZylU8JH+Qn4C/2'
    b'aE+7PRnEH21T3Bc9wQukWPUjaSRL8MrOc9hhnK2v2/OCTgIkNkNy0/ocbzIISu/H86bLQjwb62qfvj9b4eUrShZxMtiL5mi3ADEc'
    b'dLLAKG7IMtlcF65pIr1bXy/aHpAlMSnG+aYoFSN0YQiTTgHqqTNgPDNOX8bSqCKu+8IfnlN9MreeBJN6y15OfSr7nCIAmACL5Vqd'
    b'HcBTpVTOupcSjJjbvewtcGxBAoxYIkxv1UfKJWJp/SBBSZqZ1LSoytqdUoLqDMKUMvEJXB+JwStA5iTBXW4iPjg7dynXO+7zO+TZ'
    b'i/Fl8x6hGhq2hyQTnpt/yRmiRFrNIdyoHvtz9VQKPhVrhEB8n59Pl1du/4ycYdvZ9uzwcrFva7m5G8iAFTYGUpdh6c29E6WLdQMs'
    b's5KGnwVLi7N8XolO1YBT0LxprWob37t5G2Oiw3nI71pg8NgTWK5jvGSpZVEZxZJxpeJlaPrE7AOSaO8O4hWK3K7X9uaKGN+JMqu1'
    b'nfNoaB1IBrh0lSov5kJbUg2XAiP1qmdcMUPLkEH7p0wxfN+zu9ueOAwRkh2yUeWlvLo1wuyJ5xJZcYZPsQ5sugjb9mM24+jrEwdL'
    b'Fl6IBTNpmdnBtNAuEZ97hE9p1IakhgovekKWs8wka1ukPjqU2lUFeH/AWgC2FcWhSyEKW7y4GrqmBpwZSgpmoWUlzGGCjT7jsrHq'
    b'I/RJvypz9kRA7tlaexVeQD1i2kURGgKblEpnScvySX1WCt3mJamIkhjbt1Q6Zt6FMNadf21q+lpLuaKsJK8dt2lfBsMOIiJ/YmVo'
    b'faGG0l7C5h2YtoNpfFUwX5x9jsu9lyDK2hkEOpUbsfDkYAPEEYonNdGpEvqGB9DzoNCHMhZut2D7/I56spK5uKsAXg1CMuXqqO5H'
    b'ThHrZusIKALKGPdokDTNiZFUnT4jsnozqzTaciQW43lJr749dKlgo5uKHn8mchNIAladuQpo46nXlZiqowTp7FcJZq/OazC0ZIhF'
    b'4aEDWFK4nBWngC0B5kp3IkLUphU70jcHzCAWAjvxfIjuQ7lUUrL1kvceITwvAvFGXcoi6slcXOoXQcrSW6YIIpK3cnVwee/2V7MP'
    b'bYvq/7P3psmx3UbX7oTOD2z0GMsXd/7TuPmszERVUbJfSVZnmQ6HwyzykFXYQCKb1dDlLy9MCp0qIHtjjVcnDUGDJ6rq4uEOpkGU'
    b'uFIyt8WcrV3dZdEsn37rbmyQuBjLFbW3hypa+X3MYBHpINTM/Qa9alTaR+brj0azNaFQFQhplbtx4vHe11k1GKTJ2aKZsyQj0lF4'
    b'mn7a1aC1ncUEcjyvGqz4WeaRg5aK6aAMT0HJtSzB6HKtlrrah+y4hKiQFG5AFIX8LCUY5I8STiwM2Fx748n4DQDOkqTpSgc8VGgq'
    b'0fDxRppVmRgqnKy3CFvLAYgSLED91h7YZTFUpFjE93qRyIA4wkfr97L+eAXIuOZn0ZGuouYs1I4dwlClNdCZe7ZzJVweZpJQVPKY'
    b'2uaFTN92Eh0saln6ZU/o2hQISVxamobPzxXlnOIEa8VgTIz1AAFcrVBYJX4f+jsz5LapwCwwgBTr60WqGdEs4d/yLv3+ZbiNavAz'
    b'Q9iSGxSh/3p7odAtA5wBJK3AjC8umwfc8SC9whghgRNkxvSHauToXNCWsQxXjYMlg3aFVdlZhj34r0tj9HVnD6ST5wwJT8IH3Zlz'
    b'gWSMM1EtufqcgwSnC7lw2SuhFHkh2BKl5ZGkHueXV5CvYav5PeLUQUBewLpyG5AF0dctmbNh2NNwF7oad9R3oASfK5b4saRK0uin'
    b'ITJQcrLEJBtYXgZj9EZhPrg4IgBXW6YZ8UTNbk0W5rhCTw+JMS309aYoEdAYOIOMXOpMbwl6zTt6k1tS8wW+Teq8UtVCPEiIK2B8'
    b'4B4xwe4SH7QU8KpIAKCfIGHjqVskpvyOQKGnfKBDhJ6RM0KpC+s8V+Z30OIvLcD5GtDi4lZvf8zSjY5m9MgrGJHg1adz2YUgBG5B'
    b'8lqzVvvyCmIkA0/nfRvg6KnvHQFRT7kB2qabd2PzBH/xhPqanjKsYbxO1nUPeV9DVV+Fsf8ZL+sDoQ8aiWM+Zoa8pccG205qI3fJ'
    b'eqyhLG2H7OrcoCE99JszeotTMlU1vCD3T/Ps+2C+0rxzrwcNY2j0M7LDskiGU9gStx1A7qFRLpMmqx97y6fc0GVwV3ZaLA864Yjx'
    b'Z20lMO2JoQbltxXK9sZWe15NcHinjhxS+Y0VAO59V6fSNoQ2T024MA4sQD3mczmQ0OGWMz+Va4N3to9a7+B78iPr9lmUbEhp+e06'
    b'hrEzrtdF0zlugTpG5GUy+yrtCidUMlPL+Nfrkb+tJg+4KWV5zknJj05K1KNwVPCeVsOcGWX/BhEBUXbum3oDW5u2xfvVNMXswPbi'
    b'va57Ufw85x3Jjgoe05MSXJ9H7bAEuyEBDLf2ZZdmqxkh/GxIsD27pND6QaTEoGPTIpzZCK/cKpE0c6gLC939nHBbkwBVIBXJQyT9'
    b'sCzmJXpbpYC1roryhkZUb2GFhtGoz0uJ5ciJ5T5pClnsE24XFAqRy3L4vNqOmF0ULSDBjQF6DUAPOEPQC+Hn7h0VjIgchQYmuC0r'
    b'BneEBvG+XgvHkd6EzthFNEMf6qhRsm+G2WUJKUIeLjIaPTgJUhjnpm3ian2xVot5NPQX0DbulMH0WPldTds7S9CBLa50RhR58VlZ'
    b'Los8it1EIPmQe50iJ9McsWwOnVmQBcIIaAi5UQTr1wxgPhI68PveEy4ouINEO6O0BVQxsbMZIjUVu/JCzM1pywWbjfXSKfl8xcth'
    b'KuooSKQYYXcedMAyrgZUocTKy7b9ELPUokNLjA86NpWk1P9NEz96kI/Uesl8ACcmJWR2zVyHucWwmT7/rlRTMfKyc8un6xCgPTOY'
    b'OoYC+LrmPsQCTE4leTlvsG6MMJ/nuWXzBNgznMKmHaDCGJqtzmkTbBRh33V5Kqgz1QApe2vFFj+b6eEgVOLIMyt9fHm6S7VPkI3Z'
    b'atmIUjDrzal2pX2Y2u109UpLBPeEQIAWabTZOlV4mAiAyEDIntqi+s6h/Ea7N3VisR+Y5F8vvQdwRTVa/RTUp4Cu6vtWz3ZC7LN6'
    b'+0ttVkR9zny1UJZmQ/iUhikJ5KJVQySMmxxc8q4vqRs7HRletF86nQfH0aufgiAARVe7QGRc0Dg0qSz7wEUeu75BDzfEPh/+qcHy'
    b'vqyeoTd8K88Vf3ikbHZqYBEXYQXQZJT0gh7ibzudaSdlRrY1QqbtajtggZTFuFCpvAcfTzcXLUE8MPEv2AN2b3kIPoss+rsK4xMu'
    b'Y1Zd2b4+Tq1CqLLsvAtsy9CLhQEVM/GuwjgZyhBDgm0pRBodiO2Vl2IN0/IzPBbZqmCT05xU5NpswpIsfSIOFD4C9j8rpV6B0COY'
    b'kAabHAo5NmTcYfgWgksgXpicjCBgePMFvN1xPXHBWz5ekPAHBLH1FmBQhVKX9tyqHJ0Ey0Nf43GoTEkWVk6KfeYoV4oYHxxlty+X'
    b'CMASI/fL+5oKTglPH9pXKMO6kjOCtOO1P1QCelZArJlSKOGPJOGtHYEXs2VLHA1pqQ7ihnFPKQ4cYLt0OgtCLed+sWqJR5R466a5'
    b'ijPhAOgIfvvst4bACcXrDa/V+/N0ACoUKAegCB+Fz17mk0CJ1NKI5v5mcF52WhaSmhaq9+AwybLQLejkWbfCR3riWwF0ZMW9xaAT'
    b'Lg4pynAZePssTpaQcoN8IU/MdTcx166fnWnLJCrsMInxgrNw0xeXtCNPtd1h8Wr64El56hDNNS5Gbr0po5n9dunJjKa/3XnvL8gD'
    b'YNNF7LnZuoDsp503b+zJaN4bPjTeAVexiP1aRNjfRbOvZ6NvN6kxuiOO+1M34Pq3Ifz+hLTbOO5PjZJd4gqMKVBTfC60iiGth0lH'
    b'VnUyzqt2JDRXf67TM/C1N51NDzVLbY3z9JasA3toFhUVsixXZJKKDNFMiCx7tDvfVnQsHFrOtXmwXzRWcuHoKYtM2dMBWpztx/np'
    b'sD/wW5szt88jkXgNwH0HdSVa3c2qcKL4eDeFBuU+VA0O2BIABRWhx51w3PMIwXDn+kq+YKE8iRnFDt6jbWAw5pEPuiwavnBRIgo1'
    b'JO+FceVbCS11xNNGA9zOLNjyEf5GD0J+dIJfYgWWgqBvVXu9GN63leSJIygIVrbXi4W3DJM+0l6Z38ju4VCbnOvL97T4eFJMP2w0'
    b'uBIJwIPhAXw+KxWAtCMsCDQlskKiCRcVQQjxOmLYdd6agh+7oI9uLdu7sDtfHYztUJCKrSTKCakFIxOL2sbFV+v28QYH+OoKo2iH'
    b'NgdVFY2dc+F8T3ZVHWstUaGg8HKz0Y1/QvR6wNdB+9f9AqaydMwdQoBwMelBiD9AIvr9CMWv2DgAUZc/DB83DbF172wRsm0Nn2MX'
    b'vQIyrLd425OWOOlfXXNkkkyrk+p8hRZ8Y27m0xDKRrRrvoYIdr0w17t+RxpGzmh+qTmAlZi9Wy93wIvj3HSw3Lw+8Rzq9NvSXntf'
    b'+AneELx579HaorC2fVTcK0ZpMwtHu6JcmSBkq/dL+c8OwArvGfFjB/Zj10lGeY5rN+rewkP4Z4bTTkcYdJOAFQZXaCOumBx42R1N'
    b'uY2OQHrCVR3hbzSk0Ojg5nUNjUDscbucSJM3TQOf6U6R0GZ/IjfkVNkd8gxvPYEjs3NXXhqojOc3PbMEoFQICCPUW8OYCFWbAJws'
    b'uchNWncv5Qlxi2dg0w7inWQww22D/V4C6/qsu506QynEvF4iPsiW7HBVo7l95Jq9ApxAy8yupdZydkmniDxgu2qge213PGRqfWXS'
    b'CMLheFauNdHbYktXcgrs8fhVpaoC/frHhSVd30+qOsHSqzDXEZ/25ogs9xjk+izX1VCAZM6snbzqrG9w4B5jDbyJyD+D+lkDZPDy'
    b'grHkvF9rBVyauxcJfA5adnZkE8FQJONSz8sNRl6YUYOD55nbc05lf3YvAVpuvkPcY2xd0wQme2iHjavIY1u/PKGCBicbdi/J/Xop'
    b'Qx7pbvV59XisWmDcdG08aMscusAJegDpjq3kupByqluNK66TMwDMKavWO/VG95ik5So9f74i8CFkxOfMK7bDrL0HdqZC22F0uVw+'
    b'U7jCyQziqdfdA4773jSPs2JvdoKlK7LebGPenpDE83gq5QmsyxLXY0DyfIOhYpg4Iv/CSoZGL3IdJQV4wRLzL0oa/xLJJ+Cnfi0X'
    b'xBSNGl+VL0DjNku5dpOox6V5sPtNLmx0ToY03Go4plfalInk8NPGtqUj0Hd/hzRHf8iCcWeUv5N1jONje2om4yAL6YSGESAsR/LD'
    b'vAQh9d59C8yKCj71BFDGlt6O79unsAsfr1umruCGW9WMHByjitadgYAEBTyQMTzJlrbZ1Lbuz9WNQgcTrFcOfkDx2J3kzTw25bHo'
    b'vE4vL+Ud4WF2fYU7LElROB7ZNDhVAKbZEij5+YJEA4omtRcBfcQsHSMl8K2821j41Ih+FnG6Lo7sDXNzSrz7toLpER66zsloxv8X'
    b'cPLlUX0+ia5scSAZtO/+xNUEg+WRMLxdVOXtq25q96JkTLzdeaj6cC46PhJx1SkeYn6NmOeiAjupO0ArTD6coSEJYgYz1X3vXhC5'
    b'Twj1ClYq4vO8leOwCwjx0utgLuJE6LB17BegDrQ3+T6/erlyQBnPQO9a5Y/S/UyDZrSu7OsagjUibLcecmbaniB93AOLQSPEfrLa'
    b'kUkaUxPmfVE9MjhBsMfdUT00dUb/yr6n6CFoprlwyNYoWcybRPADC0LU6sIHZCunhuOlaKCC2s+6jCqaB9B5W4rho6yIY9YVyMOe'
    b'DBOOkxbnuKo/OAdezhUD834SJga1W2YG45WWLWBRs72ELqCSp4unrCqhB+E9OC+V7WN50TuCUVN6SHx6EUBzcrnRqa5fMh9puWSE'
    b'ZHyDK9XyFF14VP6M59W6gO0qHHtfaiiMe6au9V7BTT3pNyzwVCPBEiHJIJVzZQUez6NDBhdZwQCcSjlEjK5I0eEr2+ebHrwI08T1'
    b'UAya4DFxgKqeeKl7Sz6/HUi2BZJiIlhT2wkUXgsqigzYmjoTLXVPuij23kJ2YTGcPiVIloZ/B0Hs9PeWZylv+MySwBKMQZn5ttRs'
    b'6igMA5sZuVcgmajTEXtlA3sMAyVJ2wIbT4UTGp40uhE3f7J9NSG0haqqs/FQOJkryFnLu1EYpuRIhIlMh3u0r2MuwyWmZXfO9flo'
    b'uj6KZJRnBrMFQxh+3kUZIsx/gF/Xawn4CIWx7m0LIhtR3VTMA+6tSyjvWjza7fvX3QjA3PAyyMkD9h87k94kdaH5CuCnXNEnnsIT'
    b'yvO2Gy3UUxC8a5O5RE9jsIzZ7pMS9k3ql6FNhmlp88ih4I5dZNz4NCbFl0rlDhmbY9gXW3PIw8Bx6njG4rdo173KZPVBpSM6UiUU'
    b't9cDQPH6UT5SNHEpT9lPNmlMhWIdu5FhJ7KJL3wbI2/wKjW3I5WGbZe97+jNi1hW6M5ZZWEawsjFCRh4jHj5J8lxLv1Wr7IiOqOg'
    b'zfNuRQKDTCCp6J3sb7nPiwqLhTRtT4Ip7VW84y3ZqbEdGy5mLmylXJBuP0KKl3WCUffwEbWL1b8/KC030sI0omNvVnB6WNLNetVu'
    b'u1Tyo76hKNX1gv3vSZkoHFHhSr58etcUTDg2J6gi+ysOlC60zsExuvurd0cgbnWvnb09IolET6C6bJpx6pz9XA1xkaRWbla6s2fW'
    b'ryYMgeSBTgxIJjjkxJsqm8qdoA6KQGqTFh01iByQ51Jdimn2KM4PHVIJAV87R2qXVQQ9CEm3xX/stCLccLKnD1DccoUe5S4SAba/'
    b'g5ZKhUtRKBW9K0kPnQGx53MRAAgNcZWfvFaxHyjC75wXrIPRVDiOK1Z+vuK63zTv56U9PcI1xTkVsVHToxUqRWxHyC9407zaJCSP'
    b'XW28tEPCYAU1vjUuAwM4yHHBEQf4vK+0xKOAxnSMyE7erYX2JCq2WY6AZIbn//TbYpN1CVVMCjAu9aJq6Apgc4SSu9wwLngPw5Oz'
    b'3GJZV/IDxALdxisCPuX5nBmb/XMaG+tNmilULXQtwvsIk1SsRGi6ZbuKEkJ6v63N5ORM0AGhU/CIUM9M1OHH0HJw963P46LHENcZ'
    b'a9XloBG3kwIkWF3gbWKmU9jaLtS4hbugFAn3b2VQFItce1nNAt/DlWZdbiUX+kBmZbdL1ZHlZ2sXtI96KSKv3pBxus7HK7L+BETr'
    b'mtOibdjl2YWAyyY+eFP0SvrVJaA6gRCWPVpOEvfOctKD0EOMLMAOhKTOkCeEhif71rgfay3YWMUrkknayq6tRLsIPOUWucDl7ZjO'
    b'zOFsCx3gXOXM8xpDtynR29ua7S6wvDLNx5sQ7kW2UpDB4GjHpiGfTJoeIwzstAP7+xDSLDvdJdUv8DoYVNUzZs8ohxFadk+qnpVP'
    b'dBIdgAnRZ0gXLlgKXKPL1gLy4IpGCqk/gqAOK59iLQDijPex9ZnmYqUv0pBxYcPb57l2kmDQMGv2Z+ODah4MOrJXbpMYhlyapzeO'
    b'IcVDcQNdvU4EX16i9Nz0u7q3hkXSa6gLrrOvHSr0T8gJa7yAweQw55SLTdoLPxxwU9eiAImBZ0tj/7qmoshkyfaVxPlcdjYQbNQB'
    b'jmHkZNoCgwO2np5xqWPMdoI+K5AaCSZKh60njgH1iYP89pOpF5kV1M9Sr96m6HzRfbAdBIy/PFdLZ2hGHZOijTtL8jyL/N1XSadT'
    b'JIwlGZSqMVWW6PX6t9jJQSo+6AF2Q0ngUNkaY0UuLMYUI0eJk9rbVZc1TERuoo/6krNGTUGeg9cXjf4Nfqr9+qJtSyDqqleAYcnO'
    b'JPI6bZG9heKMLIMd8vmKqm3SylLPS1/h0KXZyQGilFHmvU65OHGMB+m1pnoartkbTOfVWyBDRGQip9QH3budkpukTe9rKgGGTQGO'
    b'Dui9sGDjKyzlhcWeg0V/4U5EQ5zcPGbBJLFfuBLF70Zo097XdodXN0KzrAo9+xuLKPR7d1C7kviqlsO5HX+cw+lWzry/qKL2edOy'
    b'qmPlRloIwie6AeHyKhBmwBu6PFd9uq8QixhhT89cexYbFG1P+Drido4jvpJ27NPh7qgaWavl3bLunECvadJFzwGy2+h9JIkBsjZV'
    b'znVBg7xILvTaavjVP+T7OTCCIQSy5WXZwxQHOYV1G7MHB8GWik+y7Pl4hfSo0EuaL/VfJFbWTgIi+d+GCBUXEOgZK0UZyF+jFBZe'
    b'MnIj/b5xo4YA/JwsJ8WmOG9wmY81F4ZOfBcLejl6pIquNDD23WmQJSSLlTttoLVXV+BdXCW5yv3jNTYi9E3vX2sfURicGjQj9hF9'
    b'v+UdSt9HpB17XZBMmqPo1ywJRHtqzRPBEKMnSL5AQFRbO2EPEJh6ilVXmVfVkkBaGEBkyk72EJKWqwkFjCezIppA9mCze0XZM2Tf'
    b'HVkRxFZ0dXeCHJhRnmtIRs/PMrUQ6VJSVESa2h4FqgukFvVRLtd1ygoXv8ALoKb6hGIxb6b9+QpSjiR5e660eGh4b+N1c6mN5NDY'
    b'0JzLjqhSZ0UjIZEMiNuiXu40eKVJtOPwxLuJ9cc6q4uFHwhCtysTa24YRfNb3j2MbrnYXaZHvQecSKDoPaktwtCsAnm7XXrsemff'
    b'b6p+pI8AC8pNkga4mHLvOEHPLR5mxdboP+SOEj9qlUu7kPdmgCEGtadu8HR1RAuClnNCryRW2txjVVLA6P9Mj2RAs+1p9JXUQO+I'
    b'NTxZT6o4NrDmGGXH1BosFJXaSOyn5EqmAyWh4oBK7uMC9mW8wKC9JhSUxvl66INfUAxJIAT6lV0FPG3I7n0+4pq+Q6rJoVQg+DbP'
    b'mTbnvRgho1HDlHHzbjoY7YXXLrBeufmz1cUlSOc7htPk3XS6NFrKixENJKY+I7NsKLgH5+9+RfQ/Ft77BUge4FBy+fEHoSmCf84l'
    b'ETEAP+HwNsd+0l0+rr3mWjUHjoqjEz3pFoPDCvScXtLZYOC5Ew8BoqQEN1ARalAcX0aHnO1c26ZCEhrOgORZW4KvyWdAP7H2oeGe'
    b'pT8wjRWt3+BzyAfpquriFWtpw8g5N+0SO0MhP0YShfZYcYooFx3/12r9JxuszLHZ+oHBWtL7rOetD4DGR3T/tZl0U0eFfPsAgCMu'
    b'FWCinoZz4L3oIHNwR7d9/ZB8+tnDFltFHDlGDbaeI3d0XOZ6JVkgCp7XVYegpZAE9SKLmc1bHuZlZxOrCv4XjLZMuWXRS0WZd93H'
    b'smsv0RMlJ3nyaoO1wISxZ7SC8fug5dYzZ3KlvBiIuttcXXBYX43PysRAtrQ3abKAhwTmhWhNSUS/9NCIFcB9XoywFpjzhTOVLdpO'
    b'4Vy0w8co1yeE+ZCcDNK/01Y7nCsUmiCNTJ+KDDGhG/vHR8uEJttpiA7s2wIA7cJqZgtgCj4e3Vcuu0dGSTWNlaa0pl4yLNBhUZB/'
    b'9p1n4+k82davy47Z0J77ytIjBNCRBN/zxqYCQnU4xlWX3ecrtDgBdOy+khPGgBtQVnluCWdxCUzeLuXC0kGgqCmUxAPwQst15Z0+'
    b'xMXXwxDY3Tzel9lh6Uyw4QJfkBb1MD3aSNu3VIdl9zXKC19juwkyerku7QsQxbPb5ZRYPrJktpexidgJ6qk9966TfJcD5nTXNXgq'
    b'CTjmU4OXG+eF1epBMURfl6vGEy/AhGTwx9EWcjDGPRjZwdCQxr2YIiA5hsSJQ1fhjv4s1EOJSYoKBr7ErBXZU8cEmn+VcD/ybGLr'
    b'iPBElkNXqu506nqpS/mGst/P7HH3G5/sPmygz9vdUHSqYJPNe9nR5kcX5SVgL2fh4yw331Afr5CIg8Hu52ZPyitRD7gCbHB+NcbN'
    b'/cQOm/JkuKAJaGSMOu7NpiIWwO2d2nwss7qSICjAGr8B0ztawz3Uj3XXNWTvp6t8akPRYeIAhBMbVR3W1fW4CZOSJyBQjAHbpSMy'
    b'XSWK5Iaqol08YdnBpLCDLsuOk7ryE5mA16SwV/eNATWL7WcatOPjMopLSkjxgAnLKVe5jbRsZjiycgt26cwajo42g8BsLFUNOI+D'
    b'/RgdblgEpZeWNxs44Fpu8LHEo0ofpvcrMiMVvrHPnf3J27Gcl7QbC9pOux4YtmOR+5zzanF+vIBdC4oHJw2CkG8kpM7WszOANg5j'
    b'ujvse4ocv56npk9lpfCy9XH0DcM9NlGHxnVz7PfVVJeRvPKJDEl44aXEOfJ9VbVom5ycYS+hv6TmHQhTsWMQUpohx+UaQh15xnWx'
    b'B6qUtzssKCqBgwTrtnMT0dFnU+UeeqDyMCDPLiU3tmUHq95bbkrA+t0MKwQgMX3FiNcDmG4pCyp2+UZrG9IleDQfOiCjNLf4qMmB'
    b'lYLpuD7VEyWnrYwuotKkjYfCVuRMA2eg/njzXOBAPuBYPhwnnJPeHGYdaTUJ9mUgSn8JdBTLFOm1X7MVGlzoM79ybgvfJB4XqAXU'
    b'AVZ1u0CtL6/ITP3Byfia/xBMkLJNUQlNR7pA0VedSs6omIaeu8GYTc5oJCswUQojqrUuQwLacgV5lY3Jz6VWZCLbXDPcmRSZjhzV'
    b'AUzfyESMOSGxpz32oIcErCSwVmCKuEeeczUrFjcxkf5uKrQOaPD1OzDBtm22BLQXCD2oesws61SKtLCU8LFxLe48DQ2jhKNW5Eqc'
    b'lp6QKxzQdvi5IQFYwLAkjRq5e7ZQOzdRqvTAb3cJ2RlMsXuGJqkhuOKFpu6HaUQ0SiV/o5sytP+CSl8Z0j4rYxPC0ku834vzA2WO'
    b'IsA1k3INjOiJO87v4xW2T5kkzPXeYuhw2Ta8Lo+9Qwzu4RlNjo0YTtnzKk/y3liAlyX0kMtXMPUYiixJmVMrvGVJd4GJToREBm1z'
    b'XaIefctnJTZw25Zc8OvdGVS4PwaSZweEUwoKdj6wqxtXAMcKUrgb1/gMOV6rO8q82ANLnCEUXewBJT195Is9oOt1wnRBsWnQni/v'
    b'zkAoisPiulYFbCdPaxiu4f/u8Z75bHX1o1QW3jCcHW9CTo19gjesCDXslOnMc/JpshSXPFvL1gPl8Sd9pTCde8rVxIPQva+hDxJH'
    b'sDDbNcfDnKu1y+LjqgTPmqrsWKA1os2tzx5x2y4phhHI9hpPIxIcy0MhEh9xpTDB3pRItvDRoVNJ3x1tu/kk+0GJFKyMO4p9raAu'
    b'LwZANb9eLn3/RGN8itYEzNG3k4AA1N/TB672TgWDHOlajr94Qwrgih3SM1rHfdiUNtNUcYlPT5rlk5wpM9zw/f99G/N8G/N8G/P8'
    b'rxrzfFvZfFvZ/E9Y2fy3WNf84etQv6yDjHrxDnxe4nCDtsSqVwj0Y13G13X5tQsxfrIQz08W4jea2fwS8xrb/pO5XiCv/gTvmkCp'
    b'vFx2vs1sfpuZDXeQX5UbKBG6jjOkaewPc1pWS2zFAA0RyibnB00lXEpSyRnB6d0C7e5ZCJ82bDOodtE/6KEdqAkSNakS7/lIiYc6'
    b'tezkzb2+rSpW+FzKnqxEuBZQLgxVFzC9D00H9R3fDt6Sq+cl/yCNZgHnvLTyNf3eSdsfzDgZz5SQEZI+MJvx2VeX0X4F8oGuZOYo'
    b'iLfVERSLEdQqUbbqjiNP6FFRT1x3afeHO6prws0plv65Kqxy5kFi9zIeEVSR7GfOeVKic6JUcWIkQXhD5HtDAo4dTxMVWEkEuIkI'
    b'a/BHpMJakHA9Ox3fccKGyv4EE3bSBncC1JBDMnZ/iWYYCAT5QADC9OtHt8skwJ5o4fvOoIgb/3ETWhVRTDCWupoPxThuI+qa64Uj'
    b'1vxCmL/n1Q2CCsXOkicQkt/AIyh5icy/Gd6V14iZDjoorpJURUweduozIFBfgII634Bml+2LRjdiZwj6WERd3ZZ8dgSrZ7tyvLTS'
    b'V8wD0AjToJHWX2aN8MWfWU67nQSIT2u+633ZAjEBDBlHWpko10QvExWWYJ5IYgiH3wzWIG9rS0U3xOTQFgnMgKW+OwzY1DtCOMkb'
    b'DucHJB8njk0x9afEmaIT9fajm9m8BZ+iGvWgOlXd+SqYgVQNWNKcIDhww5d66ayKEzHI42nTUS11pAuO5dN+VVxHDGD64VFOg+H9'
    b'a01/BWpKAObaTzIBNLqDqlv2uFRAq6+i5dikbwb7tu68Vj8WVo4RTN2f7DaIYZENSmnsSg7vRWdewlXO8AHW36d2SfYeNNjjsair'
    b'ndeBnFz6C7Ok8epAPaJc98RXauhtd/d3b+Hv0Vvo0sxy1VOU4QI+qy4xZ66H+yqmQt4gFlgGlcKRlfrrByep66Eh+irVUQd+vM/u'
    b'1fmGvOMSxL0JSxp4XBRt7r9G3wei2pg/0174Ze96vr3r/Re9a1rZvrmAZTVIim70BDyNpnAW0XZxLOk0pBji29fQt9AxCG81mvBY'
    b'KjGsHvEORZA9a13vMiRKadq2zJwkuV4cMM3JhMaD9N5INaVH19l4yt/HGnjF8aDm7eFwo6xgo6DtBK0qAOvmjhzJ/3h9yZ9D/9IO'
    b'RHoxDJleuObbFuUUkvk1ksJIbqtSyqVFZh+k1YmHDzsR1m49N4UfgD6DkF/X59/Q2g6AJOj0XC/SP/yz/UEf5vlYsZ9+OKfPeiwH'
    b'7yd1vBoi+5ZOU0Cs/HAgNO0OGzGZ+vhavBxAnMtR8HyeQeS2EOrjGbVzGrwD74Tbe+kwjJ/HtSnZ99IfxlwgR2uyJiF/6/n2d8Mo'
    b'uj1/RjPJJyp450Biu3LWxZFyke9MigY3WBsk+xTWAQUYn18SONpmOKLUYx3MUpitXaw+PhTYeSZk7OPrBr8I3naNAh05IkuJ+pWh'
    b'tDsIq5897+ji9VbVu5gUGqFFSoXw/jWtZ9gVMTHVYNMyUegtOcVkGPfsC9d5+4riElKkRCU/yYVxdFBcJZGZkSlUdFCfGKFxVCb8'
    b'6JZOXCrM0Wq5+GfG/O2Vg9kFDkbKp8RVtXsBDnXtI0RCG16ZA+xuLWrlH5KDad1BthJIps11yxYs+3AM2TOJ4m1ItPvqkQC9TTsM'
    b'iYoOPBvWrH+HZGFG64mgYIVb2JDCazwxOWVSb2lXhC2GyHQUV2hBofGB2oj3gNXOt4+PIcB+u9z/z7/S+3/0VxSYxo6o21FvykwP'
    b'oxAV4tktajgplGAAo1Bx/6NfzTkAIVnDC00jwoK8eHtet+fTa0QR4HElSAzo/QCq9x4R6QvTwnGeFHui0vK7knufpmyLwbFGj5Da'
    b'ewBhqle4OI7uV3whh6Z26Q7r3VzjUEa9fTDoUgGznI5YbWrRE9MBknxNymPPVQFydsQByUvKAkz30FafCiJbf0+qt6PKtzZ78YIV'
    b'+I9FjxFy3OAl1CJmWPB3mriRbHknAIgTAjPPzX1xzfP4VqQ8POjQxzTj44WfGYv9i997fsPvRQcsdOcaxkc1SjINnxYWuPrVCxAE'
    b'KL3VXjvzNzybt8HQo6P6CC+NssET0r4uT9BaoOohCdILbuE/QhOBDslYLacKAGIZjM+PuzdPTYVvN2d8KlJydM1zQdCmhTH/OoFg'
    b'WCyN9LOyeEOygD6faSUL1DT0K/NfDHL828+/HOS4yChOakAFu8d8EDBwIsNb8weQGDWApMT48eXkxNHxHeqePOgy4lZgv6zoQnlk'
    b'pAvjqPoOsZ3MCNRen0M5/nMg1yNuS4DkT/Ck3//ksVQOf2qGb46ZWcKLLhqJqZVgpdQG4BLYhqL+9ESYyMEGD9U/zcUS5orATuxL'
    b'bOKCtCW2HOoKT58vJd/pgWiNJqmk7ADBN6CbqkWaAnyjR+32t6wDskHImjqilY9N4QEy121s9LkfqSUFLaXQ2sbEh8XSC0zJngMg'
    b'zVHVh40+od269MSh80cHfnGJx9Lg20phGWz+I+WdvnoAuunMCgG7wiCjsNyFkBRkIQRYpgCG8XFYml5pJ4cVZxOeFHWQk0QzJG5R'
    b'Cl9kSBf0/jyRPdu1kdZbjDgKHP/tyS9SCTjUPa6eyNqBrme66DZOj4yDYKkDSz+xmhXbKdsUwQBlrTbc1B05OVIeOIVTYM88xhLh'
    b'cmsuFs+1figreiyebaEpW78aiye9epgj2dXGkXzKcjcWT2J+EKVmLB50DxigJXQ7kBFAc2T6JdzQqBRGKlra4lxiWnrGuGN2C6Pc'
    b'hcHEKiCFJJrlzbBj55cOfRs1xKrkmYx04csjDEhvrD98fws4zoYCKSbkp6PWAOGAunEeSPv4coKDalWObHoSYm0+khYMI1chpZCu'
    b'2OFTIEg6dg7LhcX6+vwLCAChs19Tiad+fF+HGXW0gQdLjRVcujDG2V+1ZAjeOHZYBpNT/Ydf3WtcTha2EYqNbsQCqO7yJbRVge9G'
    b'T5p9x8GhpnSZWttkkxNcQzOCE/sQhIEk5WfltJIze/vjgIC0z3IVOV12B93Wum6owj6DxuVNyqwmPeiZxZUgCzy37Np5aRL7KGFK'
    b'LAjeXwWxwOylwlcpMfNUeewww7K/mh8kb8A1y4PSJDbIriMEluDAwN10dcL2+SUMTQjzLUwOi8y8aTnvXFh7++jAh/gwsQ/BgyXH'
    b'3Ng1kkM56PDVWEoG6ADuvAPW1+dfpf/7/mfZR6A9Jz5oLUPdEnHvmdePBlHjgYrKyM3GRQLR+KyXzH2n9eARkyNtQYW/NVdGvyln'
    b'2+BbSWlHdz2DgzjBaE/xbmo69x5ZI7T9kj98/ZOXQObx9gJSyN72VmVKz8tDPJMhwKKuLal7BQWm9KtTaOyIVG2neGutwXVL6CAC'
    b'o/1RZtdnptOyhKCa45eZHqEobemTK1pK26GB7HDfQ0a4zKFggWQghXTFCKhkIGVCUJYrQSmOSi1hxXyNR7NAl9uG9jtHEV362+ck'
    b'URF8rsXzIDdLaGkVxm1rZzLZFx2fVHhGNJnBzLinYqAD01ONCEQgfg8B2eVYyJE55bs73ky2Ky27KxFVRZtlbl8iqiJLzghHm+VI'
    b'EwyO+81B+ewBL3pwNt8JeHFWMkGteHcX4c05M6eSp06IM7aPL13WnV1bMy5BOaIvuSJzkNv24Vb1e6k6b7ih5as7RTnU+5848qHU'
    b'pxuZKCAhiZelb9kCzBr/J6D6KUBFb5picuQDoGGCoGFkCo+mGg1Ts4zUoJbt3vKpKUuqshAOVY0lbRAZIaHVW80iCa5UWTF+7NQ2'
    b'Kfi3z2AOsvFQM8hLjw8lsJq9hQBTn88XeMcbdtJKmXg6ddiepCvBM97/xVfpp+5iZYUKk26VTpztIZUogTexuggxsh7C81NGlbQR'
    b'Xe7uObJDYsIdciuPT101bw5GFNkM2SqyFyVl9KVa2FqcMQI2uvPdkwYFu8pC2vNZd+LeGMKiJFwzs6OSwBKuZXJSGUItjDsy96A1'
    b'2dz2m0zjUD+jm79y7IbvAy5/790jVRZdIlqgvX1+aB8e8oT8v/JKlWO0F0qshdw+5GSf4er9J1gK3h+NkXMNBaAIY2XQcyWgLli+'
    b'XzPYgK/fI9j7CjZop6LjkhG9oZMrAE6sA+1PlKlLDB6KYhigjxXrUAVHaiE9JCFySySAifS3AB4VPlBBcuHEFg44zkWCnH7gEbGb'
    b'LRTwa/v8mlSEnJNkI+sokv6DOIeet5IRPOW6tkCUCxiugzIqHnf7+vJntFbIcc/wfNSJgT9ZQm1aywcbHDubejfWkl9GaXloFiMk'
    b'6Ckllg/cQ1cXoEVOS/iHiB6kSxYU6gMw+pElgt2HSJlu7zILame/l//2N/ndWjwYNKS/T8An4ZuTmaF2FzF0w91AYNBX9P3LmflF'
    b'cQiIylA0ITrCES32Io5d6DiUlTfnVEJSQj+NqPps5QtPRtWPP3p0wAjxI9zLVTAQv97s0zZF4EzDO5VbgCWWSwEqBNlluSg8592M'
    b'lm5AHsuGPASooTZu+FcjMYC3zs67yan0Q7VLueXr9gaHLcainTFje/KPCjbATwIMbKMjPOuqhwulsQc5w+EIKa0W7W/APKXeEmwr'
    b'dITnox9MJbtZnTK/J9NN/MASdPJgGd1uzrYx4mEnjEy/6CmfAJywPrbD7Vccu6qygqIZ/8iTJhZMTLwadlEMkGyX8WY9Z2G57MG7'
    b'rfarPsXAg+WxSph4s2sKlAset9ySHIio8CDhkcxasHjYUnqeoKhVIe7hDHiLHGRjTm/1JklUiRvRqnvyYLfOEwNgLQaihvKCupvF'
    b'8l/6Qy2PXsVXCnEqrx75rJA9UR4NuBNC/Bv5VM+/uYQryUknK39jEMcEQGIwta8Y3KHcZu/fj91kcZhUuUMABaDtMnTzQa5kGl4o'
    b'THwErbwNT2XUz/OKtQjTccz0SlyRAKZZ4eRkJBikPKiPvDX3ml/A1JNzg55zbYwfFqYto3DiFiCyty+5ghCPKafue+WgnooVSsva'
    b'ww4C1EXnQMt/hOuDtl8c84+/oLrPMrke2mbH0SDQjEPBlCuHHNriqKeWlnW//wpdQZVp53H1Rq0KEmaoJNeMj1UaKKfUuyob6dO1'
    b'yruGao8zDbBmN/dVI1eCLmn5UknVicPWceca6nhkae1kj9unYzrRt3vsPjJ1bVwOzSXEjzchYPd6F4hKYqJhhIjZjEqiyRLa80NK'
    b'CZi8dMlc+sqShh/UBfTmvGhbTNXbI0xWFhPU6qOcu7ZEvVbCyUbNPpblCfdqJXkyfbCUIUuHtdxJs94KbsJZCBiYPV8gbOJm5yli'
    b'EgHld2WlQMXChRA6JKLcw2ze/TUiPFOjllKugUKVi9PIGemxEOl+zZ9Fd9MYltYLd3orkXIjRi2rHOeOqHBGmehxmJ/isO0LYapc'
    b'HHlL1JUQuz0Y0ZFBMZ9OlqKjHhxE+oMCTSZVD80F3ANqppP07NX2HRl6Drbp2QVnB2+Io7MGWESVMlq7hMLc1KjUg0z1sq4LN3xg'
    b'dfkoi8ZV1zFx7LZi00BP4jk7hReIJMiGjcRtvb3wkj8c/67TDa3PD0WRNHdYdkCZoUULIs9PNj9QUXvyruH8/Fp9XKSNjmsY6wFw'
    b'SpGnusn75ytaXSTJMNYMS4vx5c8cmX7gK+DMXTY14nVAVvdt0+I6NrAKefUurEy3LXqe+wAofTSF7/euxKBzRGLbhKvoBbbiyAQf'
    b'zp5lumG7Sae2QpbfwSLGRaaAVSi2pV9ZmMVIrShQTwz63PoYPiu4teKzLF8w+v3utP7IaXCiV+XKCLowGg0xKKEZWBBp7OTfuToW'
    b'fTcx+TZm0cah4T6zWGWizZ9+VT+YR/Os9u3joF7sukW5ODSR0fnfN8enjz28A6zahuC2JWOfKdNwxAQOXVCgS7g4q2taMElrvnNw'
    b'Rx7xtKbGhMgWeFdVCXxBqwqBpliHxoTAbu9yq/iPH7Gk++N3KjTiqKL5ZyxMQ7mTXqkbrpNDWIE8sT11lCWwRqw1JxDqkul7OND2'
    b'rH6mxPYtTu3cNkhc20M543a0REKGPbpj26BvgUjVzpOM070aY+cFBhotziEbdffQIEXHHpXP7fNfsgoeXPUxoV2utECR9vCPrqj2'
    b'OLhx9Ts2GjLcdkslr4gP9ZBHeQ9hFTuls0oeGK4WapAcFFnEshwIzGjLzBEjliEtqey9oyEuzZabT9Wj++ecdrOnbN3RgoKxEb11'
    b'9BPg+5UIN4BsSoyJpOBHd6Ne329Sbhco4AZGhxORsLtlUGRCZrl7rqWKCeZDeQJ7PN5/o1+mIC78u4fM+Ym1wLvD2QTNsa5vv1j1'
    b'BUpiuH9nH4Bc+Zy+Ly/qgIYJKDA5JR4xBIczX32cFSklZdUTsr3SGKWN2/JJNQgzYO09/6IqBb5nS9qzjPp4QX0cxON2qHAWNcCZ'
    b'Mpy7p9/+xStXWj5FXyRSTzkxNK8IYDNM6tnunuTP7lEiH7jXl+xV5arH55c8JgycwT7UfE4UDMwVTu7VB3gQrcKWOSdEbztoDt9V'
    b'd/v9bx65p8KKL/VVWRaKoH4viEeO06XPNGhtCFXSYtxZOg0Cb0FhIc616wKCjF4XGYXnLzKZud+lBo5+dh5shJuZvqhVfbEYEwTH'
    b'dHU3+COgq0Jge+p04vM4MummkobIk4eVAVbx5ErX30SXvNzbjxYd/P6812hHPxnU1K85kuAKz2Am/40x0Y3k6PEvXHB+ju79PL4v'
    b'CcAwen1W9wO/G06Pq1UAzKjMhEvS+m1775EYvSILPpQy21UcHpRKVjyeN3Xvm5/bpUj7oDsv2DM59Ek8JLp72UrLChL2Smd6pIsz'
    b'sr/Lh41J0pKq2JDy7X8Hmmr+52iq/HSkkTTzE6JRHiaR7hjN499HwelfwZwablsg8pM6LoFwcAmvenhGExrVMlCg/uE51yzmzE1C'
    b'JbncfRtaq6Xa3CbzTuoKytQxMJZX4JIaxPyLsFuRxzVkI8mynvhjJIrgR13TDseKgzpywHhAdVg0LfmkLBZVZssvwuCmcVPfBTbU'
    b'Bekwq5rjbqB/gUfNihT6S3hcy7gDGsLMrdCpR6rfLsiQMYEb5Nl/BGhy/HWgyfHPA03Wz2M+/hjQ5MevlT7P62/+nqDJ8XcBTY6/'
    b'GjT5i67N83lt1j/22jyf16ZsGv5x1+aX89T+oGtToejPujbf70nxXV+36O96bbY/89ocH/fk/LxFf59rc3xcm+03X5vfAOgPoPL6'
    b'rwNAcztgwkQnQhX4Gx460wZAyOVFCP1fxUfHNbiQGd87Ti42ZOjWSt+Nz1yw8xvOtgaAifMpZ2wASdg1EI5LlEYkzJWegcCqolKF'
    b'QzAN7SV/uB0Ea2zsid49GNayxUm4FRgW+oQJw5k/wNlu0oCohKejDu7sHboiWISEl9onwGpmOhPuEVprtxY4KtClA/voFxWKWQnK'
    b'Otnfwl6hheLClN8HglWeQvza27+NP7NohiP+jy+aMXn9ZxXNbJJ/YNFsH+vPLZrH/u1F8y85y8/HWXYNzT/uLD9fzvLzK89yADgZ'
    b'4TYpdP23nO634yw7019Txf7y3P75007383m62x93uv/M3B7O+fvpfn7N6fa9KcEPmEvl/NLz3j6y/fKXNsnaX9cka//AJtlH++rL'
    b'Jf+7Ncm+/JXzRzXJ2t+lSdb+K5pk7Ute/KVp9ntfre3zKv3aNPtnNMk+u2J/2EXa/rw0+U9rkrU/9SJtHzdnP79/k6z9Xk2yX5gm'
    b'f+bFf+xZ/poW/yPP8p+UFLc/Myn+yIL/wLP8/LlJ8UcW/Eec5ed3mhP/DzW8f0FjGlTPR2N6fW1M9y8v1H/RqfbTXDGksmfmJlXw'
    b'KA+wO/+znG3EPMMODKIbftUjEjQ4kvgmjbft96t/Lz5k9/fGr3n+o343bMZf0pKuX1vS9UtL2j7dv5DsmFeTo/4ckFmu6hLWgpLw'
    b'k2+DnXeRf8CVwKhHUKMGBEX31CSQFPHpXZTuh733fmb4lJfmrsqzEhdfIW0HKXyjzrlTKcCy5l66u6jK8KBnY1oZ8gE/ePU2EK4+'
    b'B/XwWFV7m/xPecfBh+WvXYZLksJOrityvYLd3d1GHJFfoLK+FeEVyM13hfwysHL72xsnxWhlWr6+pgvDr/Uj3EKdz4HhDF4u3VXh'
    b'1WLHXa8NB/QBLmN+AdjWMd5c2CCQhzfRRbVjLNOhP1zDVijaK4QLxQCSKefu6YzZbLns3+xkooJNxlX+RGxEUxqWw2mz3FnHQndt'
    b'XtkNiyCYPtfrENE5+RzwtDaE2Qj4MDTbz5efQH2hbGLy42xTC6xsI4RXh0tltMGewacVMRLJU6GNYr8x8aF9iG6yUdO7CuZv8jPr'
    b'38vP9J+Xn7EiLfoEUjhpTtbAIB4a/3JOhPxEOzZq7gRW1BgQzyx2BvBn9BWUnLEzZtsyAs+wh5+cOy4vOeoMrK1VPG5SJbnWuiYg'
    b'W4PmR3jC+tYA2I/90oitwU/YrzjBHQJQyU4MVxr5ihUs4HoIphaFdPtUqNGmMj9b1QJXZnC4KMHkrbERqggbA4NKr0jl38ZxzK2C'
    b'RbX9wr2dtKbn/EihvQYXQM954x/8uDiMnrPswqzq7fmcmS6VtEMdunwfO4jrvDI4rA0jLZ5wq/p9UiDN6xzKFfA8h6f2OFAWW1z4'
    b'sistg/UJynFDqiFJzgnXN094tb3+YJ8XzxHZd3gbU4BTHp3dhFWSOeGlhGEaTCI9GVtmDBvxzmv57GyZ8egrwVicP9DLOJZuhy4F'
    b'6qSwtauT0/XsTpWmTJximoANcmy/rgpVTpDr6a+HVyEIthEWuPUHvBk7ts6JUALWZMS0Xix59KZrKCPjbbsWnjFt3EPbCEEo+/R4'
    b'mM+BfEzudx+mLqXaouE7fuBAbwdjpEk7fpN4dbqRrZJf3sm8Yp72tksJtzJm0JVni1t2y91AumXJ53hTOH/8jkTP3LbJeqK1aKe0'
    b'ypTB+3sdzYh93AbYxVRhCoQgo11mVvGgTjvjOoExM6qzmhx9DpHKRWUe4dzhGpy9HCyPbneXZElqJ0HLsZNdxr56EnwF5Doh5DCP'
    b'KUFmHjKA3Gw555WyYl06Q8EaFRDHdjDMnRIPxqL6A3HB6QID9fmNq1cP/tLA4mJaZrfCHHi6qlNBquXet9VLiINr2AhVUDvRGxJ1'
    b'VyhHZwBFDafsPjAm7LLL1ZQ8zEgBT8oWpGrc8ZelgOzut59uQ3vkWV1xG27oZO7Rx7mBmgHSwBlmJF04kz9v92NB9YHTuvMgbd1U'
    b'yQy0c4M2ATa9KXuDWMqWaXDmHcy5T02XOw7FQdfEPsQTz6PiYglP8sreYF6EFHUqdD0M0pubJ/N4jm1xFDpKGv2iFlFDN8ieFiJd'
    b'laiQVx/CYlPEy5qnqCCTc9yViVOEbr0dlJH2va1Q1Bw/JJwidATsYLY4RSSLdvqP/wM7RTCwVwhT6RDxkQYH8wV+eKonqnAhC+AA'
    b'v+w2FSJW3/7MYQCgUD5KeoEgUea7wGKmBdy9nky0sUezPKf6lzzYj3/+yH4O4Y3q3q7QbtiYsDxvQERyAiPN5zJjixSNm+szPLIm'
    b'6DJYfckFbMYIwbV85KOIme8dWPO9CRXVS0jcCzvuLy2KYYk2QeeuqVIBVbjcAndKQBUQRkuD52ciUu+G7DqV+BVbrXNP5QMneRD8'
    b'M1oiz6YL4nJpudC8Hj1oNFXXfeIcwvQN0TUufFzRy6559NRvvvlIgxu9PYaOqcOFl+YTSsYHE4gC1yHSEYlXz7zTUPY/wWzezp/t'
    b'2IyVPJsHxq07DcL+hE2EvYFnqkpQIA2Ry608m/A57Ck6okQ+pwtznbGSLosCC3LGrm8k6SVbPOmJ3WSeeIvcfL9nk3M1IoeR1yVv'
    b'A/GOPIuQ63ewUziLqDWjI5FXmkipFKj3MFKbw5hyMhaH0e40iImt3sMlzQtndOlwzQ0i6pWvwDjdWv+3BgMCSsj/6nkuxD5oIfnF'
    b'1JEqa5kt2jV1TjpnIM5XvDvEceo0XZS/L8lT2SdmTOVy28QtjA/4G2eoxCe5SkoQHpB2UEdWFE1LPl04QvpHnHNnL1YX0uGdtQyX'
    b'aLBAVFxxZqpE29quV5LKIgoaP9FnwafO6hdX33g4twP1nAiugBPQOLDv+wmhjWXvED2Oj6mI/VJCl7ctbK/ZySWp9ODUdVnGwG6R'
    b'R/Zn58pR0CmMTMhBFj+P7llcHi07h9GrsL6RKsMqy0crGzzUtnzbK6vtRaddBHp2qJ6ITTecza8+FWzw4RpuT5W4IMadnrFXdPDs'
    b'Y4Xo9IODr4V3yzodjqVUSxYoPemSurZiiiCVyINSQkyTmuuMj1DmIwTbzVjSJJ5IZCGUpKxmPYZMdo2yGDyKTtbyiSk2xahON7Qv'
    b'v+qyxYWgBAXnl3FrcAw8XXqFiwMZCcBs82bVDK48j6YpIodW1zgkjUbHeoNJU0RfjMMGLb4Zhkq21bakpNzJTXp8lAls0PFqGkAx'
    b'bdnEKVI5bGvcNhWdObslCZQOTMO5Z9EXtwd9MstVyVnd7Jta9fOFTrcQwZ2zXoM4FMAR8zjeynkQt5jPkQ/3L6w0UayI9kbB2aK7'
    b'dZA8v7FKHrF0DwKS24F0EgyRm5x28SRu0L8O+0cyVPx5Tm9OEGZhaTaTjXhzlJXdYDnpMCYHk2KosWNWlhMQrSWXWq/q1sFRGBvF'
    b'V88ThxrLQlNQ0sKsxvaBg/FuzERmMuqUIytVGOiEejlfHN1cAwEeR8DK4BtcZunv9mw7DbwbVOMTnSDe93B1O7wpRGMOJRpu0QrZ'
    b'safyBUZF+JqnGxBdSUszMtPjOVfEOwFGnltYnCwyMXkJmR5dTWtIdCE8OEuvUNWfkWEIgSFLWJ4w1Znc1+6xw2Niimu7pXr+wnOk'
    b'4eJCEDw0TotMHv16r7r9Ld2fK+3jSJmOrKHyAZWFIJvIhhFsF50SkJQj9j5GE009pNz7+BtDKt/xxCzIQhh9WSlIWsWjsJ1PtAMi'
    b'HwEkIbqsdy8lNEgWGO5DpAuI3jmSFd97rrSdB/WQyDy2q8/NuwtCP4/vAx1UC6+Q011IjCBXUOILbX5FOVRrd0qaMhO1e5vr3m/3'
    b'oam7elXreYMfsw9lGWJ7fqK/E/N8vBSbG53z15CY2V74EyGt2MCsxh1LpU00JarpXgsLvz5LTUZQoDH3ms05uvnE8BTDADAN/fCP'
    b'swI1VRKqbEytXvfeHO8eV2LCilt5LLi1nX0wP25HTuqO7hzHyarDUrNPZfHPwvCJVF1d2HA2dmtEQs/juQT/EqNlXYELiTmixKMw'
    b'uOWyjb6OMg1I3AP+shO5JXdW6Z313J/2OBsG72nJNPm9dpWN0D4BGvyMeP4iRdtle4LXzdMvSArMe4M9AH5WwHY61z7s7YAQgSWw'
    b'swTZOpaOJOEwHC2RWEzGR8fthRrSDahGof/7c8Tc3wGnhJndO06pfsUptT8Mp8Sffscp1a84pfZ3win9IgTRF2Ld3J/w4/VlFts/'
    b'v64/nc0yIwxJDRSb8fzwZ4yWhj2z5nG9ThmQhB3sD0kOjvmE59H7CIlFt4x/DL8fPwdK8RCwgTvZFlD4wri39Nek6D9GHhGp3pFH'
    b'7SvyqP0G5NEcX5BHc/4b5NHvwYTdf93hKf+4w9M+jT3sE/7lh0cp9D0tH1PTP++s1PN5Nvr+cnb+6KPyn4ABlvv0WpG00MjoJaas'
    b'3KtzjujFWYqKUptXZZUn1HCZ9DKGxiWys9WnRh297gXmx3vRQ2LHVjyMoOmM8v4L785/Zox/OxaO2KBFOlUO6tQ6sEPGUHSjvf/L'
    b'e4Hfc3sFg7kAo71KjyzejVIZwAFjxPvB/lYKpL3HG3r7tfdAkZ/5WcQLabkpm47I4ePFP54/vFvdfUTtxq/27ndMSAbTrEdGCM27'
    b'phX1sX0kKu0CBfPzBd7ioM9FFuWe4uXjz7wUiWK6r6NWRuiwK2WXgM3x3bvw4rVc5slFwwqAxsVIy65PWA3aKh8v8CHeis9Y15n/'
    b'WfGm55cCVT4JEZasPrWIxhz7RCMSUSQ6gjkKxVSVycoTm26+/0HewvzJW6gfr/AW1pdXPn/PLUZeAkdMWZ7oFkrH3JYY1Uh/UzRu'
    b'gTuMsBLujLFmc//p7Vrgg81D+lo+vpRwrFVnTR2M/AgUXxsNwHo/AsM1FHye/Aj29x/wFW5ayXAHE2xqkDdQSau+rvVBBumEdBQ9'
    b'nSNlRM+B+Qhz0draJ4KTZo9j5O5Fetsi03K24Jb64xpSyfF+lxXa9KyWaxbqQ9hGOhTfO4+YSH1oH9YTH4JBsuUtpcTHAhSGiv8J'
    b'K06iBD7kxIFXMLa1cofhOeinepWgSebDTNnfIyqKtDJKVK1VaQFaQRmQNIqZbWQ8spqz00NvGY/U5e9u1qoFfv3CV//8alHyzbKi'
    b'7SU6JaJ/JSKUPTukwMKB5CeH6zfs2/deb7Nn1UJxUPboxwrNsQIyhIGzt4+F06n2GbyXpAfL+NMfiK6kTUh5/KEu1A6j0Ug32B4/'
    b'PVZVf+xjq0oZNsWchIhX4MhGPxddRHwF9KWQOw+O4aoOVYCSpi1v1+JNiGZzKNAKUDToUzxxrmkHQ3TyiK43jjffs+7THCrIvSOz'
    b'5PJsl7OLf9r/wRzEkrTIAfR0V0OxSe3pISJH16f7vje/783ve/Ovvzf/lIsyjv79O6+L8y6sTKzPDCC8fQY0MFuNViToYNse3Uc7'
    b'3Dof64rP6b9faCveMCP99Su/vy789834fjMm3NROqxetTPUwn+krXZEsjrqPBjUhsKcWVuOoVGI9fryh4D10u12mq0zK0ELj8TB8'
    b'om8tE+sSI2cqxgccqa2JC+c/sju3Y0rXXDckrBAsagZuW3oBZfOGMOep+WCAhGNmv+4l+f47/JpsrF2oIwArEva8rJ6m8vgF2OMM'
    b'yWWMDzs4s0GiFZelJQiMN6YPDRpT9lJsn5fH0XeKmZ0h5JpxsOhq4qsADvANJ1cDsP8gO7tdbDtk8cEDx9jJApOcy1bcOw2Mnu2K'
    b'HaTPxhzqdL+tWW5QTNOb1/inAHmbjj321R8kljRWYvUnSpeWqXiDncWvErIeHnJZfFSScUzed/EfiQAHq4TF/vg3Wmy0anms2e9i'
    b'R7D2Mxfb3qc7X5R03T2PgByuGM52Ri/bHka0q1l9LO+QQffxIwrX9jZIaJ6bOzMwQzV65xXGvTshT/gOdpkMpvEvlBX3jKuqPHg8'
    b'HMwkImjthXNftL/IXI7P6XkW6qYP3xyInNLIxgrJ1/7th2NdASvQPo+8bmB0RSqYx9me1fZdE4v69g9YMvCrzwk1bHlQy8Yw3BAG'
    b'EJG9W0BddDVixGFlhKIBZKRKEG4uFrHhSyAHu7ySoSNnlwR7J++nmWh3O9P2Dk+AOUFSzsUkIJBI+DMxBdvhOi8nLtcP5wa1G9oS'
    b'vuEmggIKWeayGcS4yCvbcIFpWN4u0nIxxrBQ6X9TMQB5XDtbPmiWA70dDXtTtyWIjVbFGKDFpiO0AOAYfrpYMrv1HJnQAmoileRZ'
    b'wq+ERTwMYw6wzdx2FAZcEmPfbbfQ/H0cyaSlbhiQyZQqVrNu2Wa4GjYbsTG2AS3X7800LERp8PomdTM9jQaUbts0xF0IeLgTBZZo'
    b'M+cFMdNPzR4Zk7qZF9eD7c1g+rguRHaA+3C14QI4oaOkHUYiWvLJAo7qgubgDhlEiVDjJ//5gUNMh0GWz+Dz3/AQJqEZus6TD8ES'
    b'PvTLvQmqk15wDOlhlzMcNVyY+npbmiV/f7usL2uHJPfqsbwNL4E2S7/nfNrNySS75GXLyW8o+XsBUaCX4FRjF/zb7RvMKQZ2csoL'
    b'IBAOB3s7SIaJHbPRGZRcpp74xx8ljT7ZwVG+RKFS+Vmi2wmEql01p41+K0CWDa0drxc4AGgsczhdnVm8Ne6e7ZuZ/d9tvwlaOSMM'
    b'P4yrB8CDeBgf/0TPwoqEzpW381nAJDsZYpv0mXgyQM4jyICgQnI5fM8oicj+qSmfeFzA6xb4oyePAyPYdQLPodKrgjkP5DvlXUdM'
    b'W1YseTzsJ/ALqJm1Y2rUEJbPa9M+yoTQ1T6khSXcXeITiL6IX2IMVsWh2F5zMb5YFiFxOYqnROvebRDtITEKtiCkRyhtI0SFSybU'
    b'wK3S20csyWMBrz35AHn3tvXu2bGkAYaHD6Lt5HQ0/cHi6I0ARbP8t3lwsAqV3XuYfczUMJZNy6nJGrLl3sxWWjxagB6nhxAzc3DQ'
    b'rPPEo0dOBn345nSRxRsm2Vktn9AgWwqiHrhU262nOA+ic/XIpsDnukOwBYBXrnnNSZrK7B2Z5I8GbKj6/t89gO8ewHcP4K/uAfw5'
    b'RT9ft+8mwD+2PW7nVmfIdyAORaX6FJbuuL1fbH8DiGUnCOPHEDokyXayUBOBh8x1e0pNTvH+NZZZlb0eOThhCwbbU+/GHcI3O4VE'
    b'2SBEU7vkIyPfny/oA8FlLu4wwBJXHDAfpzepBIf0YqWTb/L95Wvdn3ZDPRpPs8fxB8Dw7/t++77fvu+3P/9+a/Pz2vkrWt73dvtt'
    b'H6Hvf/sR2Ap/zI3df3pDf991X+46W4hCdVyOw9Qt7uweIsVQ62gC1dhpBwC6H2iLdT8moGo/iFXsa95yczubKjbNmnhp+wuIjNlH'
    b'sCVwS8KqEEJDbXlXlt4o1LwZdqAMfGkJi9lxm9kNr/r5aqlUhE+emVkTz6QlnWrojoFT2eN+3XDiIiRxidhdZ9eRU8otoTp01VzG'
    b'Rs8Q+aH2xLwXGgrhcj5f78ISCHQyPqu5T0AKJWVYpu8JNfOPfTPM67bMJSGLJTHR8gAoQDFQWJ/fhwVjN5Lbe73dpb35pGJCNJip'
    b'dnNoSnQnKJIj0LbrDi6u6pjRuw/ABDxYLo7uiEKi7vv3+cPYV9qTWPtvpdlCV6z2IDhYRR4sE4HzyvGmK/3A6aIIdm3VFd6VPPrX'
    b'D8lenW3hjXH7pT9OcWqrsH2Wgj24L5Yg4Hy+0DElZZ+MENf5/DaDIuynfI9tkRxK9IexCa+O/bOc8EdnfuFdPdgRMLFdiU7Q0Taf'
    b'+qYo40GsOtP6hEUxokdrOwBie++ieKtEPbBi8TLgwFztdv/z874e79/VtOoN8GifYYsX85x38Zn/8C18oir//TtilT8Byz/znthS'
    b'8Z4Wg6PtXVTexbDf+wR9RVbJ9Ql0rZy+HreilqIC+BMGMLFP6IvJptuZIg8dclxgZ/ickULYzoOr59JL0mXay7kzkBggWUB/dYjM'
    b'+PovJqbpayIDMV36x+4hiBeW42iUCAuxifOiT46HNEy9cVN8WJugXE+k9Eus4BU3z/n8mlscMTQ+aMs6VpEn6ukKMwDWv7LbUcfb'
    b't78K/6z0Qpa4u+/qH3La60mzRwXSlhekreczg8hoOx0sjttccGJBIK35dRJbscv9f36qflb4RxYAWB7/rPDP44VGtQhgl6V/IOx3'
    b'G9dKj372FkOzZ2ycQkW16G53mttBsyRv0RSj+Mqsjx92VPCzpfZT80jbU5FJeXspQewwXSVioaMS2XNDzQQnzOgPlMq0s+yVVSa+'
    b'uvYc7ihJ2jLFuWaMCG3PgZwbIc4PCNxKIHc+l9WmPSO733YPiRfmOnYf99yVn99fH99XijagZkE9rnG52ja1D1uumf3nD9hRfP+B'
    b'wVFj2LtiYxWp1FSr94anfWzVL6+o/uTq0n3CXrxf3qx6xbwSTprdj+HsXKnm2orr4ZED+1gtFQGeh3FTPFUrsxYOEt1X8v27U+pY'
    b'dgk3P4xboyBXv3mti7zEg8LJPa2Be3viU779grcOwx4a8z0+R2z08h1ZALkAc01nlhLmNhshSlHLQmtzcRJ7yDjNt+PKIzxjNtFw'
    b'iiGPVAIA3e0Up+JAgUnZIn9jxH+GpytMXuzoMwUZmdDZqRZHMbI1OlrPCAasRJQQstkxluS+Zsieel/o5T2yem7RmW9MyGJgTfVJ'
    b'Zl6D2QcaFK74CBkeElokFZ6X1JKF8/Ax7O/fXPgcw0ILnYOFBGBnPBd1LvmOPSI3M+5youyHwWzNMzq2Oz/nrnxbRe1JDL2nc9QI'
    b'n+/LOEhzJ1x5QJAZTjvkrmf/hLj1nSh+J4rfieLfI1H0WwPGMV4xj98aC42/6U02XedjK5ZcNSb7ge56KbqD20FCNKht68sP4CH9'
    b'DAnBvAsafqdOvz118kVDzhIEQmROSPkBwjklpEqsqG+ORRJ4CFyLbYd4l5ZBDSJAuw+ReTTyVBHUGiHOAsC4lyoILotFjmkfX15Q'
    b'CiBeBPi3nbnQxysk6fb7ES4c89xr5v3X6KJ5e+W/N73xPS4EQux2oGFz5uOyCIpylIug2EmXRbhrALAPLGeURN+MXYRp9HF9NALB'
    b'RoWg+8Oz84XkKMommeQuFwfwC22qg2NrBkMySilaXaejM1CzbUWfkut0O+2gayRi8WIEwIRG1bb655RYfiU7diNZWdc8NpDOSI5w'
    b'jGjRWeS1AGXvfgRZ7xFKpbNw+3anEOqZ7IvIiYZYF1zdCmVNAnC2tEiXxOpTmqFXuCMzQkIMoQbvwi/SkS4MhavibXtei5lOxcpe'
    b'EBRa82frEPVIifp0Ke594vCJPV9rjpX2D8tGOtI3z7qZOqMVIniLvMiu9gZjosfsiMhiwQOxzpcBfIA9+dUg5RyPAzytbT7Ys5O6'
    b'PImKrs22BAHbYOnyOU/c1YDi9kx1ma1aDqeUYGLz1tH+aK5GewRCQ9QrnzoEIba2q+Ty1DFrs0wqugR66AixleXqEzx0KTGVXme7'
    b'kg9IRQ5fAz30ygV+QuxRsswd+M/crp7tKCLS6hViN6AdD8XefEoi8VAbPEShnmG/U1etgNDpsb+viOzc0EKoNVA9PPcHxUo0N85N'
    b'hDeCvi5Rp30wkZ6Jo6h9AGkZraDn7oMH8anH668iFlejqhzBkz2SMhgAhj09ZSN0F6OuXpvaRlgSpHnG25x8RFJgawPB1W1wOK92'
    b'ZBDB8+hNMAfd0zITfn3JVAFM6HDNOJjllhM2S0CPbxrEvk9z4Vj2DBJ4hIPiW4Y5qW04F02eCL3YVrX3MkqLHWHbZTBajU0jmbIJ'
    b'hjPDAoRwFIy9Bc6kxuJRh9fmUWG7T5ydndc9J8355UZ32jEdyPM49y7BaW6VEajBKlUx3OdPxIiFFJftHkdIESOk7mQLGmk4ADlk'
    b'eKu3udkbtnEljZkV0gAw2kNlDPHCVmz72B+9W+OBtIyvoseM82Mj4mHPOKuozx+QbM/7D3D47Zo55N6xUTQlLi2UqG0PgPxi8zu4'
    b'qnquvnggLwzoGCFNXZDVcmUYrj9yMztEPS75yVNpDtSv+/NrEsYBKv5x/0DujQ3Yb/hwx/bGkiy0HYRohsCe3gAxa+wNSz4fFawl'
    b'BLYQs60R/V2J2/4Gp7zH8ANQXEPl1rVNGuW2pWnoNj0x3djgs7Es2FFMNIavLetnu9XRA6wByLW9ciw1QOcoUIyPRMI6JfzIC8NW'
    b'ZbPr4wZBnwklkx26QoO8zM4FspIzy2cmPIMit8R2QEPVVuiEzOj+XB+e5ccCDakTvlbojrfsAYU8PuqJAeimijwIPkU5Q4yxm9ET'
    b'NkeQPiT3LfKzZqep9ZN9rIVUEcMwf1JshIr0TY8eB2DjQ1UVTwYRxiHrh5MXPrhO2x69Z2eDnoe0dXxSZZF+ip1h633yZFO67eoX'
    b'iJ4OkoJFionxdKrS0OkTf57O4YKBHLDi6CJn96AQlEfXsogOyHqcWwLa0tjKB74DWKprE/lI3rsbbdlndDE/xfkqbTLbRzPiPJJj'
    b'PVp3HObBnM6S78itCwzZBfBxZZzHPZU32hMW8r7MOrzv66wuyGuhP2aJwoe2KBdQUZ5e3EiowrKv5rKN/lEb7yuyVHRbQw+ULBXA'
    b'dvHmEweScm45luEQeOFd7mxcPQ21IyRoc/LYJNe0PXIzFlzkL3GtACHm4p7uM1El1nqUNOlLiMjA4KNmOJPYhi6h83KOGpdDpaJA'
    b'q6hdPnRSdqoFkR32ds/1gxrgClCQhMjsYZ2eG8dSTVL0KPrmxzopo0NJCMBYQnoG+PBXKvZanO+O039Vx+nftpkQswotrl/XZiqv'
    b'ztEv6DnBYjiuWvO15/TWWeKIQEEp57uz9N1Z+is7S7+2laTZApo5zTsY5Jmv1tR3a+m/bXKGEMkqWJ+ErOZEnHNHIWApwGqe+CAM'
    b'Zbcso7U46nZzuLK6h9tKidBcrg0jE/LE0M8ll6/VVSk0/6YX4mmM9NQh0Eb2qOYF5uReFTaUFpeuioQAW07TUkXRbvsBQmnGmAwf'
    b'2L0sLEQtRg/IUn7LE2OVtOms0gqRlC4dUZiWniEOF8F9vNRWwohSL/rvJ7MHRCLZ0onpRLu9lzVz3gWhtawXXIC7x66slX2dh2jF'
    b'O9Y/eAR5eGIEwmmSeK/TppjQtgUB6DsT+W+dfWGSN2Hs/iQv+T8SkfaWd/ynWcm/nITd4df/bBrynXV8Zx2/Kuv4fOH3STtoJP1F'
    b'aQfNmOYt5l+fhGx1Ie0WrOtnk5CO/QlEk3VBSh9JSOLg/9jUaXy+6wBXvedKzBFA3wxdWj+XPZ3P3yHs1M2/3rIpVPgPXi7BfHlQ'
    b'Vc+GDQ3h4moFbKS3L2nCyCpopHbXgwb9iT4eotyPhbyJfHnCvffB8+TxGVqFirtRcD7ZlGEMSJMlj9RE/zoSPTKnjX/UU/LJwaOv'
    b'1SX6SZzgLa/0Q6FRZokOhnU7xx+WVFkscsKdBbM9IQasTIMq7JUnxDLOx5f0qiet3CeZf23hXHrnXAcTn3WXGc2wVb51m//20rN9'
    b'fkrP9t8uPUtgwpodOJ5db/N306Jt30LO3+q03wzEbwbi78FAjEtgEORse/hIAg0Ny4lsH5QV4PNyiAPufQ1tajIOexxMsWW0aGlO'
    b'XsWM8OxBM2C9y9YARlihf5KrbjsRadCtY6l1XPjAcFUmZQ5PEklwzexsvf3dNw7i7/EhpEX6/iGe//NDMPT+fT7EbyMhTsRROGTH'
    b'rev2x5f/dE0+y1BDnYhMGQmhoJ4iwWa345NFHPijDkz3EjexN0Tp7ZLqmeQ+TNpTs0p9G2azI6l/y26BhxH3rm9Sdatewy+AICsq'
    b'Nvyb8X92Oix5M2Z9+HCOfA92xrGadHMalfSV0Pd4B1LvwcItYd+TL70HpGzsOunrzWpoBQOXegCzIu8/kXhUuTdvz+QImlAlR76D'
    b'hwRyjpg6st2nfVp84bPE+HyB6XQZuL4WtzHULYNj0aT9d240pP+I/lIq5vS3n7mBp/idsgCFkLuEGYzKVtqwvm62gHx3BnjBHgv+'
    b'0y11PgaJ194u8zTYcrbDMSAM7WEU4QYMAwcDyOBTbpouFSbAVu/qr87UgbJkwT7xdEk/FVobjup6rvYeVmi4RvWrgmbZly3VEy6d'
    b'S3USJ49yJG+6Ph5ZBOd+skqtS6kxRNDItQe2vKelugjSWXig5iViBU9Euo5TjOXmTyg92fanSRIGcxPj954WAftggvfqWlJLWBaf'
    b'as1d6b9rks3uXYvahjc9JNiMUiRYs5Up7kRZbrbEnCB5B/7g5IpNouKu+7n3vi0hPj8rl4fqA5utGzYr5ksztTNR9QaNZJnyzNa/'
    b'fYaDcluQKihqLDDxtN/sQKOljFvpliuXLwi1VQ2tRD4i/p8OaWNFzsNqNY+CFJmc2+4u6JKHQwrLwqS/IKE8QGfFbVsnMDM7eK04'
    b'ImtK1c/ittW2Xnlif2dvqJV9gTw0vBewzew5EEpHf+pdQpg3E4ZLriGWtqv1QHU25az22IbLorGq2Ffa+ninXItqCeMS8uvG90cO'
    b'uuHVhvjHUuvDlRm1qoX8L3I60koCOD2Gd6ZS1Q7zW3Xj8+pqIvSe0ISsKfbWFODc0gygkV2wtq4+7KI7YffaPA6xoodjh5ntnoL3'
    b'296K87gPtfIQ5MvNmzaMxRX2nXZPdTwYu7P8H+AXEpx0C+sHVLCVgV2p8QMYBMvH6Xe2JMw218XSGqBghpCfrX1ZF8tlmcTeO/Xn'
    b'AA+xm0fAtsjq7Rqs5T5N4kN4NNOHoE9hOcDJRjg7aLpIgffBieszjwsGzFYw+vwHWytwnKl7IBdB7P38KT88Qgt6kU5KwEz1zqPf'
    b'joAZcnOWwoRcIJZcaC0EnEr6MMDKorBQdkJX5El8ZwUY3F77w87N00f5ljf7Lr6+i6+/oPiSMuWrTvlaxvx3FF+Cav+7D/H3L76+'
    b'y6vv8upvXF5Fp9uO4ShcqvGs7MAADU6V7lOXpzkqhXBoLW2fK4mLIK5tsjBMUS1ke9CHW7pzu1wv+1WDtuV8kHd98kTOsbm5UqDp'
    b'oVtMCZbXyesdqOAhAUSX+BY8y9lB3Ka7h5HqD+HV0ZIKaalOCXlphg9iHY/n1i5Fbpm45SBhMjSkz35Cshe4TaM82UGtaVK0rZK0'
    b'zoPU0ffg0stM++N36Kkc8Ltj3LjDTNEypyee0pe3obxqMP6h1/5ev/g1hbU1rJYMnUzSutucqn7BQNUd1FXRgWS2JR9erxCILXb2'
    b'l+C8/REyoZna33DQag0r06bxLyO+0p9bfdjGZbRz8xlbbNRGnis7SMVMOJ+v2Nuobt0hXKdJCsInEeNf3qiKj1kQkd/jYx4AEGTB'
    b'ZPJzdqR+eN1hKemvGNVj8XG1npd1Z3t1310YAHSkq1xkpSKDWJYHvsVRPxhPR6lhaadluS0qDdSGu56TVRqMldA0KFFpMDfHGKFk'
    b'LUG6VB2KTe0A/KghaRW1g32SKYfrrB0aogZ+IMGhw1ir7XkJXFEkPaFbDxsI4p4Fn1tbMCCzDTrjUaGtvXz0T2lhP26Vh99IHXXt'
    b'0XXnpIA7zInHDbeYiLJNrApzK4JN9cdTrd5JYEJo+V5lhOOu4aB0DkHBpRIoNmAiPvk1AzrbuXtFMSIXbrs79g1W6GNb0Ntp1UUK'
    b'gAdBydm6paB2ZTqJpElB7PGs+znvD20otuDnkLIgc8nI6bss+S5LvsuSv34m9CfVIdGUuLXE91Douy75rkv+tnWJbVvHN6JRHbKe'
    b'gEwOKcbegUotzFaOW0QK4d3kE+q8bSQf7G1Xu/t7AuqFcttO/lXhogQYxYaW/kD2jkoJQS0+JNZRTJden8g56u1muI13pPlTZP3H'
    b'm/Kn99dnZhTQ7q6dXCx2wa8XMe/trae4NpuynCx5Dp5T6+LI7BeQYs51S6BfUBT8pAroX6oAypyPnB6rqs+yYH0pC/aXsuCnVcD+'
    b'PaqA/V4FpFpW1jc3mv8O+6b8dN982RTP56ZAnP1zY62vG+vn9s3HLtEifWyk37Rv1k/3zWufhCre3Uff1eSHrS1D1p15FH575Sga'
    b'O0rTlt05PmyHxSTZb1Fl7jKLLaEIMCEjYKTk5+sg6bb19iwVfvvKyslO/ebU+MNXbU6kE/lywwqBAe71JVRfqkWXqHhkzKTmQ9Vt'
    b'+mjuaTe/qocHA1xcfYIHQPmJ9sPjcskW9N3D63FDZqS53z+hIqXlLiuUJNwaB3GcMJ5jdITYQkDYm561Xe+93vJxV4y2lAtRHU5M'
    b'poozXqgOLbEg0Vl3FIXN3TMjD2o4IwxbmXAGG4D/xyo+p/NEpDFtDaYRcz1Y6PZ5WzxjJMLpm8Sm74OarY3vqu+76vuu+v4CL4Je'
    b'/g8h//3nCfmXP8oz+NuM4K803nnoCLYd1AhEjPYM2KmYr/andjAY0TxCAWu78c4Eql5q0m7t/1rE6V79CehFOjEz1/v89vr4dgdC'
    b'AhluOmJHPoYdl8t580AJF62bBpKwWYg/T1YPHy8oniHEtZ8XC9eWxELySjYKrF2pSWWe/PH10RMb7PTICBtompbt0PevXNGnuLfj'
    b'NwX3r6fg7o0NZlBw8d1MlSosaZ0ehRAH/q18guTd3m9KQqY+Y7wTb4+Ii29c29cLTqjl6tq+Qe2WxCzYL0f9KeSfkl0b3/onEWr/'
    b'/Vuon2/h3+p6+BKRaFsGtPZa35zbX8K5/SOV7j9/4G+ndC+X0P9Y6b7//kr3ghL9YcTZMf5+xFmsMj40R/b/pTlyflbOloA+SpA3'
    b'7Wq1GsRTM+Q2BjqloBDCHFA5/XGuNnWXXZepbQtc1q6apNPisousd0R1u39V/rYEjn6+MOhuIEda086IW4EqC6lXvddmt3y84X4P'
    b'L/fFTw7veH37/Ozhrd0hJYgAWvyNJkJn4ltJjUcoWE28jGfNksXemtXNY1+7lM7RtPXp0VcZXbq5XtXB96NFLuW54oeRug09PC/d'
    b'pgzpq+VeU+HjQEo8x/aNy7rQ9MLa3KLs8u3ziHY+ETA5XiRb5otKLqYpKc8IUZV+Wp87dIDPj4Ph8qw9JP/gei7L+iFSpsBfZw6U'
    b'83YaiHOCfI+BOg1DpuH7tCfAwRQfC+PwE1jvTtguw2oJLy4sdNg+t+8PzxC4U9CGReBtRysa2i3pqsWKcpnMk7GDz+E76egCyOOq'
    b'hxxFRAE4FiclABlIgRXwUf+WsiZKGk/oalguNjQ38J6c7jy7uezZPwnJp6jCbdLJwLJ+tvr7GS5FI6UYMh08taJPWQTxmXSobpSj'
    b'g3vQn3zFtTpzttHxs44uQ7cEewSTQVyQw33vLg6PztkKG2g0JC3ejjDFsFLPnpZduiH8ipfGkHJmbLlSKLYerR47ztLpgwpu9Q1n'
    b'+89WZS/d4IceHb5lsujR/rILw9JlpH9Li+2FnzVmaOvKCz8ghlxJtooKf55+dYQnfhQz6QFjozsRdN6D4VCRJ2eON2yJURRKhaDH'
    b'29IHMYa8n5AvZOV8rMSuAsSOcdGJISW+HHasXJlWdz7yyNV1tzuF/UK3yDJ331OkhViUDBeVlFyj/YvikyW2GGUCOBrVTFKZLCCn'
    b'Wu6vQyswPTYqfh3XYUPKqBaDr5gkaA5EktaIfaOxnP2jJ21I7dBIT+DOSU6kiABG7K+qRJR0d+HE9uDO257dJPeBQgX4JRJzphYH'
    b'QNrj9ubyg6Ol3KJKtT9iQaWgQRCpxSS62S9XpTsZ3+BeRzt8Rm4xh20/rBqOby7LtayUso/knWSrnjfc/OMt4I2eqZXyVr+fdgVL'
    b'bbv286ZVjfTGUW0TQgqL2fEqziWv6srYMSvR/bKAb6XCQGpsBCWBpaRbG7SnxZzQ3pTFzHsvWnCzO88C53PjUmGwfaILMj/Wki21'
    b'yYBsS/hDXkwSF83bvBykeIBXurctpChYWZwV8tJdgB/YTD2zIs6txc/tzx3dBdRsH/gfsTPooVhl/DjDQQMkKE9P9DaQKJoTRYV3'
    b'oJ2KMdRf7GaS4Z9XfXZHrDEyOYLkMtFHSENmu9o6/e8IK0jr0uHZNa8ye4i2IjXsdtTPsy38tLjKaF/WTXYaz95+ljfu7vOI1Q52'
    b'efEO0UYwdqnG11+QzChdoDFfVx0V3SGalAhFmJd1rsgn7r5J6d+pB3OGAFdJQ+fEmJVDP3SsC/w8iI2jdJ332gZUuVOzXB0ypItd'
    b'cgKB8orQ7X4pTNtFQzPT5WHtF6EkIF2EGuHFkhQQEntkOJGEuO3de2PZ3rBT43BUXTd2FjfDjJQYXhYWNyI6rkNGqUR36PFKx7sg'
    b'PMCurvoVOJHHI90WPXN75DtEsFS20Kn2Lj+V026rhu6w1aC2EwN0gorDQN647jQagERVVEDao98E++oJyHRxOeK943BJQisicIoi'
    b'eLTY9Q3uzR8ydYgVp7rneIAdNTlb2x13i1SifWF5nAuF/ed6cG5kZlcNz6bDsA1N7pFkJTs53DXuZGCf2CL76YFX3JM+iAVVz4o2'
    b'7C67SFzXxMIFWJelq9pVbd+/5F4aE/+FcsdJVsnaDT3ShxZfBrTxWiQ+lAfVb2np13DHQddMbFCB3bei2O/ybmB6WyLHsXVAQmPH'
    b'/plwCD29GXRfUcw98+VWYJnYSaFxbiYIdSM2zsfXup4XAvv1PeNH8jhQ1fYhJg3XyPi7RTVAHT5VJEXPeE+aYvvE3loWKw/jtelq'
    b'73IPRDDlcX1k1ViWoln97hr0hDILVdPWNLLjA3TDEsTcV7gy4ECggRbZFZ8zVIrb51vBcKuNAjr1rWTbiyt93QKCTOccJ0e6iwBz'
    b'I/qUKT6MEg23Wr9qgVuKWePc+X1hPVLq/5HL1xugYdzYO5T5ey8HHzFLt1cGW+7lBfQ2g21Tm62mInvl5lhgT08GV/vXeLIrSB1I'
    b'l5bR2u7dsXntzNljPjugMLb1Na9cmc1bPIenGX0TFWDQhS3NLinXbcHXFmOtW/cjhfM8gQagq40gdvQUKce4QQGtJuAWxLy9pSe4'
    b'wxYKPv6G3YByMLFF2evGsCr3jvG6vnIF7UBVANBulWABZvXHDS8GtgBYD8DezK1WkWLZJ8VGATrjJu80yslfYrnWcfvbLb4AYN7H'
    b'19PerYXf4vkAiuDIyFtd1lPIEhdN5htRDuGkgltENMlt/Y4EncieLxNyg4VaAcmyHOOgU95WufWspQ0E6+tcgMPDrMUhxRbeAc7Z'
    b'155py7qAuNqe+NwcSOpYu9jn+2n+z8phSdn7Q7C7G23Q5fgt8hU73nGe6PYO3l4I21tEseJ9hdx5W7CMA8/MrHsOACwlHs9hILy1'
    b'lWRTA+5iOR2WoL9xRAlY+mHAMkkMHAhAm5tybrh1iSQ719iJZqiayA6xYmtyWIc9zSAGV1tF9BU143H1rgP029665d8Ol7DzNCF/'
    b'wJveuSHAn+CUd9WgFsRoCw3PDUAEsF5rUmPBmtEOqHkn2FrjBlSmy5V2lLUIY6dFHrqFST8SZ41NI4qxS1Kp6U9RvoItB3+2MUFf'
    b'9QqgEk7VhE9jlAZIojqYhpsF6x+6tHmZPHayiFVZ2JDswKlNlxSgeQUdqKyU63qw2EkdPCQ3R4jgUdzcZ/m2IemF1RUJil34ZbrN'
    b'CMW+alM3RJEsmR3tk/pUNJZPpqgV6rBtonGjJkTf4VfupIoiU3CrOKwT3r8c9qvwozglsxb6PHgNrVAXQYgJd6L0wHhU5xR3EcAs'
    b'BjZPdYySeNW0mBlvh8AbHpcdvUWvS7DAYMDZBOSJ/MMC1I7khvyjTmZ6PtBhz1Fd0FpXyGGUvXgXLeoaLm7qg7QDpw4/JKVBl8Dp'
    b't7Ld2rrj6VFwbbJ9nO0XICP20CMbXgt1NklURJVTF2e2dW/Qq5VS4CPZjrilrt0AjAfqudYndrQsAK/spSwsrOhjJf4CYlaKQxzu'
    b'MqJNTP5d2QDiVdslb9kG0d/Rwq8ZgGUpy6dMh58OyIeYMlazDt9DhCVmYvZoUkDukbnFTvgGDA/aiNGX7NxPlnvHRYKHBSybHr45'
    b'tl1tRXf2Uxb9fft40DMieHEN2JOoY0bZwgBgMczMBsrTdCJ9Avn4CmzqYF33j7AVD1wRLzls02I23yG/XMcGXBNA3vkQRxNVQVwc'
    b'20aAEjdlxsy1uR+VxbSX8YIlwlaRLa82SWltq1Zsg0puMPtXVp+Gy1KjPgVrkAkT5juWYFQ4QpkT2G4k1NZr5vD+KCw8cf9StayM'
    b'RpVYbHezbyfyXm2e6TBEUl2xcFpI4I7CQd6b8v2iizbbxddG2+f9AYTBMzPasd76xPZqbiSrRI+PZylWa4lmCqUskovhtmTPq5wn'
    b'0SlwtkDbu/rn0QhtU62lpuik4Xoi1aETgogbU/dRU72IIbKFm6iGcey2/DTwnWAjHr2ip0NCQnayr+XOFKbhiRuryvy7oI3qL1Bz'
    b'NvQxPEGsMkKbtDy847vJT4hwLVw9sPq2vVN9FECeAJfrxHSaaDIBZc/lEhZEE6p9dFjCyovBbKEn6vkf+Y2d8R7VALEFEKPloM9K'
    b'QpYu8u7xULZLlsWBfIzoT31nl2VxsgGRxI4ZrbCSYt0S8AP3lt7eVtyDNLsI4yq3kd33l8jxhDoiEAULTt72w1hlw/qM9pmFdwJy'
    b'Zjd0MbfP7dgB9q0NDLOlPOgSSCZa/zt6fOm/Ze+0Co+bYzgaCGp0xRjOzl6xSLocXj/VrSuUM9P3h/BR9HFLdM6K5CpdcHcDFlGU'
    b'cizl1hips78iCAGTY1I6esQcZgJcTvr9glNaUN7Mh+7QHSOiKPW8ZMB6p3seplTRaljLIxxRaTtuqpZ3DyxB6S1PpOfhFxK9/YHZ'
    b'0T6O3usTiLNdHWO3CBfvK76AUsh4fWf58NBWrY60U9cWjOveXoKQuwDARN8zy7WH8NTCfF4bRN1u+/x3g9D4m8wuX5PtGlM6O96F'
    b'EVNUvsou9kn1F/ulAI/WbaYsjJZTaIfmVYOW0UNy/0CU2CW9qx9ZloE4jeYqGGGmJy5FhPchMuTD97a8HBFdbcXjIAmL3QMcFofT'
    b'E1EQJ5Vciu8Ymepthm6hWGu39vKWNzvCbj1wXC6GpFuo4UjdvZZQs0XEYKc9sEMWawUDKGIQOGgUqdy98gHXyBNu11fK9jigpWsE'
    b'BCx83/zY0h07fC1bJoQ49vhIxXRgAyRl2TKxtyeCatw+Ao5belx8ewnZ9vZEdtUWt/LEM9uuHsu0pzJiu9C3Y5S0Lk1ZRkfD7eqG'
    b'RwnkYt6G1Icy2qsWVVvgkWFHfclty4hyqXDh+eyeA4WKFX1S3zIW6Fr1G4J6icnLuEZgh3abz+c4GPYxFAxnpCW2UMVi6UinT0tf'
    b'Lf9EFijSEttqlnHMU8L682BFudGqijacZVT8SNS7jyoR5QpqtZ5pwY1Gag4VMXG0tdbTYDOoV9x8KaossiDD18g29fztxpLyVU0P'
    b'OOTFcaUY6QFHX+PgyrjjUqLwmIj0nOzJVUWxOuOWovdKg3Cn+ZS4ACBL/VoiyPBU7J30LMQBwaerqNLiScnU9m1s2GbyvuGdH9lZ'
    b'Zwb5JICI7jj86yfadbZr7C5m+hl3G5U/Qk0po00zAp/DRAfY1lyYuLe86iyU0qgs11GQ+RWtfC+fq8VC26KnXtvrbZtD/ITLqqOy'
    b'2xcih4Da5hbK3fvxxJUH4fH50GJ8FfaBwGTmQh0XKsEPz83WaMRwQNJzs6boQENoztt0CnU0cF1CjE7UEmJaG/FsBYkqq7TYSZWY'
    b'RquvRrJ7KB5CDoywIlq7nQtlAWwkGeDRelrRxrWNwTiunxrpsNVhIANGqtdbabW2AG8zCno7uBNHupLpDqYjZGAz8mfFTgS6ZzbM'
    b'HhxdW3352y1AtTF1LAroQ+CALL+g3NenXGtT8b1r80Os2p1dVP2RNWlZo07Xb/tRvlfHjyzdHhQuq7eLlo9g0BT3OQS5M1zMJyaL'
    b'tqS2yRb7fI6TEY+S0ruTbEpwYLbXa5b6HT0zAEVZ6kPOt7rLp56yueQOmm62xqbUGVhe9fqYHE3CxVt+C4GaAfRo2+FBepy1oU9s'
    b'B7r6MECiygjjlZQ83FQk3jHDloNHOHwYxveeEcWKSAcwGxC6i16yLdUaDnkgHlbMTqdtqrgtbY9a7kMsiXybpelrufsrAZBhy/CG'
    b'DxGwQSuwZ7VaXo+WbwPw8BcqkguspWev7OMNFAfh6tjHXPjKLfNCFM6HptFM/YMCDtNKv+urPNXjLjv2tT0dugxuOsK2rjKxpSbN'
    b'IQXKfMwZbpMAK2D7QycbVbacSEyuiw2uDigZI2fuqJwRlP0FjcSgK+zAfhAPi+Yky0Nmb6o2d2vrgiopBrAkvpfxx5PdUr62iqK5'
    b'uAIDdiQOVxisDRDCEqOsGSBx8bRbr2UpYGUGrsY9dyLX0ePcA/miSEguhlmCxUAdQV1DL0A4YJ5/wpyhf/maqTxWvtFc8rv/tT/w'
    b'/bHUQcoZ+5aVFl8rMeDChlDs1qYfTLinx7yuW46q5CSYo8pPKOwnIe6wVDW7WgVWkz3KJwF+hGxy++iVbqw5j0PAAHTQ6wTS2mI2'
    b'gN6d7Fl7DF7to2jcEDKXYE6UbTKL9eJh2tUEpsincoAmgdN66iVmFYgxpS2HJ8OYZTiikqNiG1qlcrYzQDfaJeBxTCeFyu/gIR7N'
    b'MmYVCFP6uIL0gk7FRJ203+xhdzV543CQsBY+goOpPHs4QAdOIIolZsOYvjkQRXQ0+cU6hYSH/P41sHiqMJo3PZKHWZg31bluaoBA'
    b'SkmD8S7ai51MO7U7O7IYHoNZXbGzG8iQ4waWarAuCm2L0zM7rIzusK5N6ED3IDBzr1vNZZVHmbnXmerayS9ZBtNo5kBfg1o65OFq'
    b'oJt/dUwVPBNmq9Kfg2HRvkbppwTr6pElrMd15EeLC/QHurihezlz/25G2+tElJ6kcHOHCzWWAETZiNJk68zbZ0RpC+F2xdUYHOuy'
    b'oe2vtIisFXP6CQTktl07RqjtCR9zGfw+oUhDlIYDz6WV4DcaRXiUz35ZgrSkmiueKt1gD7gZtPQuG3mXvXCjtCWDHRzjzm0GWhMg'
    b'dgZpS45QfTkrm3HUmI+m6RGmuZUtuByHqBCmSUmtIGsZpply0w7x+TBtc1s22Y3nOAFXEoSarsFusWVG7WneCfRzwMXv7MbRrMIS'
    b'JRRw5udzY5ppJ44EYmVQ5jJuMZrvIH0f4BMl9DUFg5LX25MFNj6zUsDNNBZkHij17AYrxagxqN5MFTfsvJ69YPR7dm1hNMI0gSGd'
    b'G0EQpie83pqQmP7la0LsgcboQHe3Z3ttEMI0ox30TMPQq+n4HQ1EovtX8wA0keoc6GkbgDavX9b4RnOPYo5Rkzlsf8lK5p4w3CYf'
    b'vvFEv4diodfbJUb7de3b2yF4JiSPn6XVU9zShP1DM7g8LrsBatfqrAMbMTOTQp7hqYzFX9zm4W7UnIfBzgHu5rxa8Y1gyzQHCGgi'
    b'tjW6RbwhQVSTjniLnNqWiWzH8v8YVlRCI6MbV0JmlyPrinaD87TJqdWywpu53yb05yvguB9CT11XgnrSVAk/anWVsF0+VOHXSeNh'
    b'kkJbp0RURjma5VqJ6IImA/NzZquRXkntweqQ7R8mic8T1q7IFtuFNUIlWVEZYgtVTkIq6KXS3ipXLhglCO4TL6Bour4/OPUDLCdl'
    b'VncTgB0JAEg7clfPeqE42NLW1GQ+SKjt0dPje00lxe3Chgv2y8Nh3DQPxwKhHzc8Cz8xtA7WgECchyjcn2weWjLVQKvPuPEfKV9D'
    b'ATlx49v62tP1RJKny5XT4rY9eMJbpuoEkiMSXHU6mEjdFh8I64nL2ggGA/eK/SilN0wXn2gkYbNT6vQRiYIyjbxCkhEJARtv+ixd'
    b'QdlSEeA1a93UWSDBGm5JVReBbRm/hdXersAqXVqM+s/yWQB5sVWpHJoL+xJs379kD/Kkd7BQdMnT1mTS7vbmG19AK4/pX0SkxHuK'
    b'DsyF6/z/tL1ZkiVLbGS5ofdh87CY2v822o5i8BtJdv+UNClVwoyXQ8R1cxig0EF+C9W2TEYQrfRxe6a3MIAAqv64pd+n+271Ypef'
    b'WJ6sXknj+WiezsFR99iGFyfMofcx42luZ9YELnvnoPNkT1LS33l+M0mxbwOYGlz4jNiZvm6T5ZRpp+B4ykx67JijLobY5Vh6vaGO'
    b'm+Aqs6UTQb3AA7Vti6GOzEAzGJ5omLGA0+khzRBDGEKTPMycIHOQcz9LmLYBWzgBDOD8NbfLs+gFPBGzQ/2N+xybNXtQKnWkQtRq'
    b'ZHBASaxaQK4+WIq9zfFFiCJHkYcX+zhBlQcRTr2nDwZyuTcjJTf0CJTerkjjnv2eAGcDcQymD9EQvr/+fQJuegMWhLiVnJ/g+i2x'
    b'8trJBdZi1LXFscOOwAKr/wA3t7jpJc3/sJiwYW7dxUwvxXd7I9saJ1ZYr4TbhCb6L1kDI+mYDXyJD3LEg8LGwkjMwDrvfIMveBEQ'
    b'Bvdu1R6XEJpHuVYEK2OhssfzPDdWBUrbHDs3Vszk1cIH9E6//wz6546H8KY3q9H3l8SVI72HDML9xnnFGda8uRqpxYfX5AvHd/+8'
    b'qo/SN83o8QYZTkHTEnS/s/TehxZLUOG51NaAD1nkoAVoMfu+HoE26a6AdZBXQ129gQW+T2q6HhtpLqTU7qla7MfxsYADmecF1aZn'
    b'4Ao7fMUPYCnmhY5FxjTs19ZkyMlYnOWajPRF64FoumQ44KxhW5sVvC/sZqvl91H/AtfShtn9dQHUqkF87MXQG8wzfR6ArEjAQwqr'
    b'jkIVQhbzeuOx3NHpvV5DlN2zfVH2no2IC+ZzIfXmFQWsR0Ajf2If21tw270Okg9s2vi6QRhfiePsLKtBrxN7Zcu9PN5RZtismPY7'
    b'BklJgWRzYiXPQvkVmWXLL66sspHlBqeIEazBrLZjwPGFLjT3sP26ju8bNuX3EXUEBfqbPVIwQwNZludkQNc49AFOEBuE6vGKGU1W'
    b'0pgJgXeOj5xRQGZOYNtDQucTSAAbkCmUoSbo8vfBgJJs2XRZH9JxlmGF9wpkCh/YK8FEzGLFRugd0GAmw2kDyb7Z8tOR46l1/fSh'
    b'an4N6w1MkB0ZTp+5hOvv6LThckDq20AC2c1GSBcfID+bWl/CLdinBkx3do59OuH01TAyHtgrO5TyrktMBkII88rI5ftxyLAzqxiH'
    b'f9p0eWrxFS63a9Mzba7Oegfh1fRtjc6SgS+Rp9c+LS4/RR/Q1+8AEbvULBareD1Bwi7LKzek16yfU3fs2HBjeG+W+yNx0BjXsPlY'
    b'Xja7gJDXLkbvDjev4inSo3dnBhO0lUDie8yI4exjoRsi8QOGsfXQGkmJjmH/1aInwl60UA2tFy/r36+IM1J0S/Q41Beh7CtYOyCU'
    b'oZafHCY/xu/7JKzjrhn1EQnA+wyLAdfwXX8fIsD3FDHyxnYFFRxyLbtxaedpqF8HuEsU0bVhsx6j0A6lYjAAvW9+xiwLXWb4em1Q'
    b'RvTmGD3MOPesULZ9n5LwsEG479OOYbbDBRrV8XQVVqSbXP2p7IH0XZuz397PivIa09ftAyzoLMzCHsLQu+Wg2EoCjb9nSNf94WGt'
    b'PyZ8x4GaLSW8HUDgdBD7d5O7KYRolRTqoCwoqWU4UgML752TwGZ4zaHneOf35s/3CRUbnCUUHrR1Li1hih0cxOJCPDoGiiwMBqes'
    b'DFDIaqo0MVYKAN105SItG9SeebMIT3aB5jStOfayWVrG5LEx4b2duAMGxD6ZEbpxr1SUaWeGx4moKNPG32rgqcCad+a5TG2ZxO07'
    b'BUBAFIw3A2NuPLGvvxiL+7h53mmXoPn3C3otWP2UjJxccEM8hV6Aeod6ddyauMq/YLGtT0uNP08KYhSQ7/t/AdVAxDLRYkA1BceG'
    b'Y4eV4/2ueDFMZu56XtOoDiwEye+bCLmXtw0QlmuuHN+dKqQ2Cjf7Dxg/yeSE312sYKht+H3eYC3vQ2ysrGrux1ExIgL6UR9134Wz'
    b'7gSXMIgR08XqTmxdehhx6JZvfjY65eWr8Ff64K7VFvMy2Cc605EyW6TkzWjRWga9DwYzS59i2tV22zccktkCntVu3sxokXCxoLK5'
    b'ZoW0W/Z75nImaA0qu+FOV+YVnABHiiH14aZyQ6miSr/B1oZZ0XGa3+GfV7dzTCbwyeEXnJxyEQWtrldSHfHrqQC9T3TE7OgBuHss'
    b'zN9owU6om2+ZWuQKs/V8w+6C6PVuYJdAwcW+r2I4s4seGMXyRP8VCAyuoCISpwKqY3LSZrhkshd5DZ8dR3ExCi6znmkPD3lAV+r2'
    b'w9r2smvtYV2c2l7zGjUNlPy7O6+66+M0U6P+tlFQBRs/0xnic3ZEaGau3UXDZJ4dlsvwcv2e0XvjHHgHfISN301vApMQYz+DdBx9'
    b'ZCwFmHCnoPHvF2D9TIF1J4a1PyfHJL5Ets5xfhhF1d8BdmryEvIt++aSGjc8+aDX1Os3qdgj7AL10zCqA2jVkajRUYaYs1UwhiAl'
    b'3bPOrvo2BB6mFKe+3wX+bJ0eL8V6TwzOdA3tOczMyw7b90aMXu8TKgkivQsUNbpFs7/ZfWqLeL3LxqCwMMvmLL+wE35XV7wTrNDW'
    b'q9hJIkGBi5gsaY04S7zTMhONr/gL4GW3fDqnQs1YZg7IHUyQgeTwtKaz7ERJw0qRnUMU4oWmcbvVCdYVbwziJS3RYk9MCasJgTnY'
    b'FGFUMC1a7N+HBMkIa6NmCwg11IftqdPjh/pnqHc2Fhi//sDCCIr7/vtg6ZdlC7RqEjm6Fs/DeUrQofFvWSzk/q5zuss0aNmX6L7m'
    b'HAM/BpC+hFnM63m2icm7OUN2/wyHfKZ4T0vwGnmJdnUuNk3zm4FglUXTjEsdHPGdTTOklf0hRuYX4kEGC+bhkutJ97ZByRuX1yyk'
    b'N69qvEfg6g/llXFQY92IpQRJbiXhRpmT1RsIETaOLCltZnBCOSvvY2AElJIDAQVuovcJQBuv1Z3ZQStiEFHxyVLLQ1yKCPRSO7jB'
    b'obYHqQTfv1fVvE4WeFtrvgvSCE7Cw9mCOmUN5FGBjT0iDor8EQoioWwdUCENlmzROvx5fHTPm6DIMOneiMNhYc7m1pRLNh3vIzV1'
    b'elfe4PsrlicSqtJOxfwZgiD0skMSmJ8KRORGlm1BDTFHx9pSB/Ia2QnhN9oHjKUhh/eSQsSfB2+NLuSF18h/APo1VQjHYWL36d5H'
    b'UEbK+PhIoonZcD6kypvH+f9TOhuswlih2Jnt4HcTWNQBdQLBsd4IpSHUoDelOBmSRWRVSCIWLc6mZDZio2LxDwdURpeR7SKvoujA'
    b'Tn0QxJECeoNPgo3Ib3yKRo3u9xUAPsEWxZH0cVBI61o4x8cE1+MEBoH5y9UVFhgaMDjqWxPY0zIcNkG7GW7HscWPBVht2r7yimIP'
    b'PL/MIlCDH2AJvZxHv+Ox0dlA2NJfgx8KDba7NQNzOGdUshJHdWPwByU0EQyscDvf0vLyShohMP4HjrEWuDYbYqMKVorYODaQcNSn'
    b'bOyDtARSel2AwdFcJM3gBxAKpb6YkdZx3JN9yWVtX2rc4jIcxIs82R5/nq55U8vQlev1B3R1zZJab1BXu8cnW9nl1rGMXSxsrKBL'
    b'CMcdamyIqWEXv/PlGllAI6TC05c/RKbA5wmd0rTvcwSRiQm3Adj7EAZFYrL4zerZQTHMvuOIFk4sSrJ8lQeKe0jsw6G5FRhDWS3h'
    b'81ERTpwydGvw2Iw8R7VETMCJKIHUvpPxZvE26qega+/n1M0Qh+zvV14xhO79RuEEZzd2YCsllnhKVhr3kOozzzd8CBOa34zSr5Vb'
    b'gaG1BTpV87x1FAmABSuqJd0ag890sAFbX/gtM3aHQ+4ypbj/mSLoSNeZ7uf4Pg+cDZzVoPJZ4dYXxx6mYGqENbkmxzEXxKx9IjpY'
    b'69tTE47Uo/T1MZwNRSa9czU/Qxp2Q9v0ArSmYH107ivED39OAkcY/qqUeH+loBgtm7K7s4lfFgaE1TwWhMMtaJDYsmEtLvx7h4Cl'
    b'hNsVc4zRFJYVvoiYeEN4v9EowER4P4A7CEk61dELkzd6QzulDw6Vd2yTqMr4yYSY6n3qXW1+s2aBoYtLprhJRMNy5H2XJnQWdZlV'
    b'GSBzD1yBnB6t30d0CNh2V57aXhl7OmBCLheFMoxNso/YKyfxA1X9exV8t/QeEuACTKnZa8Js6HrOdDOcyz1hoFHPpgCWxpvjXIOp'
    b'LQXK/+EEMQEIC/rcu7WKg8cDf9W7zMiBky4XFHx7HITH1m9g/XNXzGCT3OZZnM0EqFDIR53uIUkngJPl6KYiM1YeuV7hnjww+2ko'
    b'AEdQRhdrL4xSksj83h5credHAcGGco/lnYHlHaNz9MMOnwxsY5jThwYzbGHeHFSCvsek8EpCHzGqQfxqYkMWR9pYbfJbTjmfz+vv'
    b'V8QOYXUGe2qnFqzLNbV9Pcco7s55NUzG0r5j1MRW3Xdpktsdu0XlkXjxuh9hmFGUFucLdur4bVIi2VZkKUj4vSzFooQXHzVRLVRz'
    b'x9do0F7bgyYgADbc9bV17t5zsOtkP+peGhgRYBvhLwM+nQfVyo5eGVAKSK0k+xpv6Mnc+9moN+wRr8HgGsI6XBHqUcs2A9bq6waS'
    b'FKWXWcrl7DPgKb5HZbx6XQF4TEIMrwkw01IVTB2CnQro9cYmO2DWIPNX91FzN/8+BchxMxuPzboWxKKmjvpdcrxjNRwJcax95fDO'
    b'tjLXY7V3xoZb9W8wn1dMXsm9UdaFw067O3g5WBOODAgbii5AsGJeiyKtvj7riNMc8C9t1ix3JzWPQ1zEEnUQ7c8z1ZGsOBFgtvOP'
    b'/yRPR+McCQmoDdxJ7+r/Lt534USCNYFbmSmgeewdtGnmeaDzSJGn0R0rViINOzn4WrESeWNVOTKR9ZUIsRHL5OfUcKznWFh0Z+xh'
    b'cfAq3B3Jq2bjAq9+eCfc2JrsGWJ+vJo65KYTuze4p4gbxvyqM+5sZp8jPtP78ZEengipbgVCxPtTn9ioKhDnfbdJYCo4+L/aFuYv'
    b'QpPnWW5IOE0AC8A0QpDN32lR47kjYRkLVTb51X+/IjCYNfk0c2IDIdirT0+eQ1hLn7L2aeGUB9kSh4EduMTEwU1eULlkHmxd1oqp'
    b'789DxzAGEAJLp5v6AIzdBoLI4QeaKw9ufo3BD6ihswM6sRTBY3P8SALovPF4sd8BN5XtKyuOGuRUCCC7ujUNrQuaS+jdsW5+9R+u'
    b'iy1WeCv41BmdHeIY/34BJG8i0r25FPlzijQrIuyDW/KzFJnejoNh9ejH3p3W4IJlN46VtG8ZxvnPI49qGBvh4XDrDjCD2drpiDru'
    b'wLEkP4SM9ywjCqXITjyyY/gQJlZS03seBt81nb9tYOhW3nB3cQEJWSYz5uyefy5ZJoDXOBaeZbLMigWITdHaeaAeh6OZO4/Xqb4b'
    b'fbf7caNg4Jzo1iuLsuJ7LcM23q2O01YNuYwiPttcYye0URrS2BuGMkCBc9+k+uE3joXpCLnoZlqvNQ1m8C9856SnAdLrYN5nMVYy'
    b'qd9ggl6mxAFucAFZTzfHLZDPNWNz2+mF7AJhKRFiNLKa29KE9cB8Xt+yGtpfPTUg4k3z47IeDu+Um4bdR1pes7eBgZ8gBrDGNocO'
    b'sbZ+HzhLEJght0UJVQY9hKKedtisL11gDiCwfT0vjBw0v3r21H84CbwXIyxTsDtlzoywGoJ0EA8V1wCC0sEwMyL+0tkDMi+xv96S'
    b'Doi3EKgGCgkQ0euaUX7RXw9enG/N0D9FbnEu6ngHr8Oh8f22cBLzSqPhYDltpIX0aLsYEawehGwKA22VUW6s4Xg9NAZhI440wAxT'
    b'2zq54saddODn1Jz9LzdgEKYYOdkZ60/NBOjeP7NwY5ix4obK/57l+3FjCEUxpRtrBYLMCIUMt+fBfScOJeNJQiqEIizTEzWWJdme'
    b'LfUwVz91c9UNZxm8Fu+OEtSLxtgpV3xHiuGvHO8laC74OySLiObije0SW1XfTvQq3cDeYRL3jh5BoOvb0GGftPDLTHOvAmm13Y87'
    b'BnTXnVsxJI92Q8A3ruLC3p1/wkT3pt94VUCEWKCdEtyKBiIYURhtyfn1Deve/4JRsO5p5oDwBha6DuztHXPjxxc36PrpZN4cbOm6'
    b'e9/SGrNytI00T2ZYyq3uUYZBkXiahU7QW3ARAFqt6H/5wGBG7RnHkVUwHajBx02gQhvXoT/hHzg7vRNt0T+cxluqHp1xoSVFgdez'
    b'w6t/6qOcuGXVHARhU0OSS0+hhtCHxNm90tAF9wvSk6OXEHUxnOybCCYiwvqume6XO7yo7fQdByxSZpGE2JqynPwCdFszvCgNFKFT'
    b'IPSuEOKo43qF7r0BayV5gmaLruXEbq7QCE53w0DkApkPu4OTpMYBVcT6TvlhbiChd0mMaBxwNKWGR+1VQpE20IFx7IbK3p1gpOJi'
    b'xKBBviHjwnIL0s4NHdffL4BTnLJw8s1eguXCgckduDNpHWGSFfEfxfmUW5HaK0T/b+arNPgtGRWUkx27kvccUGB4iAHmhcPeeEZC'
    b'7HrwdZxZr19T6yM8in/apO4hW1TrDeo8wjGkEvhMX7RdwU27qFHO+RXvZ+v6SR3pEybpvCunUxw4AaYTaHJ9VkN8kytb4dm8c2Db'
    b'NZCtBjn3GnVQVlksKw4u/QH9wZXA1C96iVcKWQ+V6Kob+h8J9ZNoVEXfw6I1oUA4lyPcRcxsQvLjECm+JqkpzdRfBETDIoeG/PYV'
    b'B662nRkmry4T0vIhJADJo133Oqdlxj2SvLGINl/yy7QLlfeCpQDnc0amF+80+Fj5OBa09vf05FhczvwOo2logyw8dwJ9SN1wPc1D'
    b'j2oBFeHnn1WQLEU8FdaQigS/YXDz99cCExWnGuf7z7nwmg9uV//1gCtuelL55AZWZc4nf7cfTzT1CbT7HAMHsLkObzH+gJA/8iMw'
    b'qfeR8t3DpH7XNCd4/c+GaNbC7AQK1JA5Vwi9cIKpyNvPDcUCa9hrH4PoyEWknJmGJ/gESLgYvQdrPr2vCXbg+HdWSzfRrhCMmArV'
    b'fMjFvLkCybUGIjecEw11I8ccpstMwzgK8HA0QS01AhvZWVx/D8AKDoNGSxEY2AZ5FONrR2Szft0SR1AgoM9rW076NLLY7R9B+RX3'
    b'hlCy3MC4ZR0FfHmiHSHYYGCTtKLk8w9NzvpJQYxASceWWLOhpLyvvtq/9O4A/o6FOC/HR4R+wUuGPKprMMAQlbI53BUAF1KU7kTk'
    b'ZfNdsSLGFD2Iyhi/IkdowdDAnvf92XMDCZRseHhDyhUAOEXB2X0k8Ndfbzh8Avcovd+vmCxMdn2t50uBA+eFp/wBf9U4phdnTBRj'
    b'bs656aq8CiB35AR1F1/gKHyhUt+gN09sNOhm3SuXsszIYMx36XXf2V5+KoWDF+AMyqrTkZh2SWvz5AC5/Si6vp1wzcUemAHZaz8f'
    b'7XucZ7gmF743SomeFOcqytKyS9/sXVglznt+VDivOC3Z4Oe7wKId0Xq+C6AOjK0zFoxm2X2uK8U4+TiV3BgvIUKj7Ub0ljfAhP4l'
    b'y7zwJ2XlCPsmoEFm9gK5ZIYBQwe/Lm64wBWwzLe+3BRAAlsK/89X4yImPGkEL70B/Pkd/A42HPCsjfYmGyr1f8ucsLSCLFtJqEkd'
    b'xWBsQdQKDsfSX9pbLni2zFhLrGuK0pGJWVkxWMJrAXe1YwIyCJUyuNpq3v88czOXfT/eYgfyM0o2j5JC1zpcZEJIIZQja+V5JlN5'
    b'P5GuRCQOvI4w5kWbxhLMmyQ50PFf985Zcsrce7RAq+Fm3WCNCa2uIOkAWe5ohqSNgaaHyvwdco70iDPMuLocjZKWF4MA85wReC0v'
    b'3m26WhE9cGuiQJacJa8mBvsnbZbc3Prdbcy4DcHP6clKyVkSIy0UNmHEyBlQZxQ+0fCVUWifEDvSXFyidXYMl8i1VZnrzWrORhS8'
    b'dOdwSVDCdv2s+nkupOYrcg2XmObQfu/0WmDCJmq0udoRE2R4VLE0x46GB7htUafp0pgT71tfOV3K2t9iG7TJwWFMYRwxTqKCwOsw'
    b'+gzIdThaW9/AfPmeR2coON5bH02gJclvJKexW90t583NioSwhew9juLQ2vzJdHYrEOwztXmPcXNhFhZHVm31XNF0MEri6GCjrcg3'
    b'gsUyHhKB+vsLazj+8uMiqbiuNdf3Wk74Z8G3wD3tHG9BgN1w7DQMeUkKtJQ+Mp0DCle87C9MB7ylhScCNywC73R5bEqpcA9Hkd2W'
    b'DbwzyW5ELmO5F+334H/J/QzTgy2R7jH0VY3HmXLUNs8DTLHwf6khhyD0DRuH62AfwseG98lyQshV6PqwUPc4k/UdG++0OyQcTVCZ'
    b'jL0kprlmRKbtCj8DJLob25VD08JMme3GBtSMXxu1nuJkBDTmChheIDrp8iggym0fxYrjZx9Gk1cnfUEiyurpRcObvvnfaJw7gdiz'
    b'JrO+g3MuI0aZwPLngYqaubXtcGqmz309zN7w7zXnb9HGcSXYnlsj1jhWcSUdkKTaXVFe4RA6BZSWQPq9MZzSMTTCD6OfLBGz+f3N'
    b'MGQ0mWwlQEb99qcRwwd9uIaSbYJsxu0gir5+4iASmCujNVeHn4PU1qwchCijtFFDHjUT48oO2TvmQoYeuM0ZwjGLzItXrldYT79e'
    b'3ARTMkVYLJVQyEZHjBlcqTspIYTSmMVLbMJf8eaHbDeaAGmkZY4ScyFW9Czcds25kC7zJg2pMyII3oj6SXoV+66Wtkss6VGIh7c+'
    b'QurBtuGb+64MZgN4XiLYUT38uLJDfV+aUUw5mED56zNJZgnrZolmnQRzb5+Vg19HpDd7kpHfJ0ii9P1JGIKSuL2L1VvVZBjnXe2f'
    b'X4ui8HMqVGvJ6CRw6m/gA+ST4sS5ifWWlSANdmiJhp9aJgR3s2GIo9KZgQFN7FjMP8stZ2SG04yJrQ4WsliZ2b++Bpk5d7r+DsoD'
    b'ki4neLIyWea+fU0Q3LMHQGBSw1lm4AHeLITJCMRMpT1tclE0LDf/0CwHfu5JaXrf+XFd8tSU8A3Ncc3EMlAmJeWTGYFJNcgcSCfC'
    b'ck9edANOqtszXxGFzPHLDyvA+fuOS7CZIFu0tOvY2CfNFugE8uE9xw1aJ/WvbDfKla3Mq0DA82mUy/k5sauGntU85tolo7zVscZj'
    b'A1dr0o/e5yDuQbDaOxNviZU0GNyqP/Tin6dlFAmcYrYMu//P/xCIOnTc9Nl75BbmTHpwO7PesH0cbk099KTgiNxwPGKzVAJQ4LK5'
    b'diRYdKLNZ+MYetHXy8JLGjPUHnXZSqyEZL2JuBTeCMQpjlqiuuJoPSDshzcC1wxR7A48Q8LVg20W7iP1HN/QNl9SaipPlgCp8AKT'
    b'lGe5+4fudhqNtcx/QXbg+BzDvTA7RNbcjGtE5pxcWRckqO+DiNFKka5cxcE4wjILTVQEljSFoTT32GSwwrKhVFPfG5Pz9wtYHEkG'
    b'165He8NMJfnKVNfdMjuK+fCG2IMNUMbdwChlLuuG7L/fbNayDRF8+Lb+fd67/8dWCetB41YIUH4vgGS36b8BdtZtmlNJZR5s1fgx'
    b'2jxT/MYNR0QNSJRd92iRL9KW389JoieeyZXIl+AR0YUgqokWV2b1hsZRY//+mtBd0TNin4KPAWK7FDhhDTDUIWdQ7uuezEqYVh8P'
    b'TkMLITd31DrLP8j/3oj8XpiywymJU399u4OjtAw6tjVudA3sJcDMqo9gFHIoyqb1V98Ar+Agwvf1HeoMKCrWaCliCqEUfZDv8zBG'
    b'eF2N7TNl7dUsBMP5oihIFEo1P8aQgKVaPkulJuPUNr7ULrgqdES+LxZ0SgQf4tuRpFGsvcHWazgvQOzwXFpVYKQgSxh76J1Il32v'
    b'c0tjD6U9sV+dPRtckrzBD+IlWFvM5eNW1LIBgDXqcrMmKTCcmZoB2Wq05T28/L3Y8uLH5/OGCSgtLK4/K045NyZiZl/7Kde7Qf3s'
    b'LmLapABoP2zsCDIMcE5jaxX3PML2d2ruiTDsSsG72uzG1f/nudrdT0WFlZ8hHnCYndh5hxKpfYnB2p54GTfORcXKkbhh51nErDNv'
    b'UnWzICrNjKjZYxxud3rGWGQ0wCrCZHx1saAstOXkOE5mgUbB25jLC9hvjZboeo3FsI4iW70vmAJEbrgcYT4BYNnDZYYIQD7YZDKT'
    b'XEd0pFHqsZkrjeh3U6Y3IeXMV+wZogizuRdzrKUShO03zbv1AWZKC9K8bE/H0LXke2/OGAK4IJ0WQPAZwo+u/+4eboYF4B7Emqz4'
    b'mYPcsGj057fCwLZguYrOliuwr9ngeq2l6yr82B6zgx1Zk3N78UP4WlNEKS2UoFf2T2ywcjenAQN8MY3W3/EDwbdJntqKfWbBbjrW'
    b'EoTZtZ1MNq4FBn24FMuL6TtW8CVvEjDJJSFTo2XMb1d8Ry/Za/w5Bhzky36e3vFH++97ik68pnLL3Sx0y+VwxC6OD9Mt+cFlD/b0'
    b'HoENPiUi3gg68pt/KM1GhgXQKpZgFzmY6tWxibOulVR0Nk7HEGQUHYgDjrWDuCAtyNDNBhGLnqMOXTOaUU8wqpw2S09epeJAp11P'
    b'agFgkY/zy93pFNe5s2pCjZN2KxYNUM9akYVgbNze/VRX/8yP4Lu8Q7JG+s8B9RP74iQ1GoW/XzECT8J3qpHEVb1BvQWN7YgO5d4Q'
    b'ah0QGTFe9iiRpFRsxWOEDejvM9tAmhI6V3PmFVawpR09TsgXllrgLRt4UGWFd6lHbt4F2oXM/Dgnbciip5DwcPLEM6yDOQSc8L7N'
    b'1nS1BUC7pN7x3BnEotjdI5rcidi+WgEnxboBToBS103UY3JnOtN3lfxw0pY3yMz3+HpVD1ukCrlpBhTOBfB5UoLXqECma7DUGxVk'
    b'TyzhbeVTjIZYRtDT3ExkPUeG+neywQ/fOzmNOyf7OZBWHB6jTUBoL32SHXWoh6/olBmsNYJnnJ/DZllV6xi3S5tlQKZXVEsc9QqP'
    b'qNyaJLUKCY+ohoS23qUnM6kTOzV4HO6/rLzhd+1zI6845wM1KRyC6AWIeYXVW060w/B3Lx1hHHP+CYy1d9gD4ZMH/G+2irTDgDgE'
    b'KYS3HGvGzjn4cfhkdqszzzTi/1XD7OnPo+NEF7Yb1X1JOdFHW0rfQmhxRtQQ7VJagjLbDcf5tEduDAwfnNC5vqXT/lJ2lNZyw1ix'
    b'AgW8j7wmHMa2jg/9o8MvTZwnopj+PHY70DCtW0uOZeF/P58pvg9bNxw4XXiyGaxAWBbMuzAI5abQiXXmEClvcDC9gWjculroexYC'
    b'ksjZwwGoQ0DlsSYNEwSDyuKA2ZK+b92V7vYgoNhtG/WHZcNiPUtnXv1MH6jo0wYhGl9lTBVLL3hn/HTIRLa/FTMT19rl4bbqe0lO'
    b'PwAQwZSnyRzQGEbY2L4nTY9uEQMO6b5iRzDD50jxmsYls5LsLwhUYjV5UqK3cCcfN6OgZhW00L4NGv6tCHQMEjDy0O9XmhDny8xQ'
    b'Mjv5bBIQ3CZZFRuYrox1SgAP7z1FTmotEh1HI3WSlPgd/i31gPx5JJjMK34f99ZODZrZCWaFgs2HRugS897ko8WpOhBfNeAQRkum'
    b'L0BrMktpLRf+PFJbLkBcJSXiZ7ngsBc3MeJSXy6wTeT5u7ReUrJY8dEYYk7gLDmkHkQreMqjGUwAM5pPKplQ11Jn0jRvi7Boql4w'
    b'hyEiX7eoEDTPbP0bcTr741mqX3CDKho97J6c21CVS/l6nZEudjRFkYUSfsikYxjfp4n3xVrahOUCB5THDGUlutLD28wdH/gqywx6'
    b'mEyFRJ5Z7nEyJLwM/DvK2Ek3a+x7OY2BHyAN6YyAcaagiTUt6loABJwf1FUjcqB+P38VTYgD79D1HaZpUrs1E1vp0sdslUCO9Zkk'
    b'4+G5d/9ckjt/wG9N2SJbRuT1lnUCsBzC7oJaAwVgUGuCW/P3C0CXHdWUOd7L34FGGlFQRlSSHD7PjIaVp+UBUjSQBLTYWhhfPyBA'
    b'vzoEMBaZcNohxPH3mosmOg085Tzgkw+MpyTLNT90qNPANutybvqQnb0cjOzQYa3BuGM7XDw89Y7a6Aw7Ep2IPsN0o3qfX1XGd0Cq'
    b'0nKx+14xQhVi1Jk2I+gDswvu/pUGVciWsfpIVbI8eXAdq7lgHZZ+lODrRcqMx+bJDEZ5Gc0dl7tCCyldd2UTiwN4uJq6GGPyU1pH'
    b'rX3BlF/giRLIGtF47Jkyw9SwPdmTkkjjTvrHTSy2gEqQPhNTmDwH2/a0LE1hHY+Z8N3nRGPqeiMRWCd4W+M03E0ZewBwyxvZZnIR'
    b'vVxuI9pUghgVJBRbL/x4amupE6X9JmE3tBb79Z8YkIfUAuNp+nG7W5nJ+PFAAAPCYmKrLgv915+EJrl56PSgrJEA58rgI6Usn1Nu'
    b'E/ABLyNAXe03zozsX5Rp0FSNSk8xOkpIdpoMDWRRgkxqL9AQ44lnAUgoFBAMl5MB4xyx5fYkZOBOpPDX6MAG7BbY6TU1+xCLsM5P'
    b'0IGxgR10oF2Lp1ZskWf24e/ATEcUbceAA8Twz0BKFWSzyzFaCaqRSLm8UxxK7DnU8sTeAauCs20VL4dRxQrXlgvZVY3eZ0gU3N1l'
    b'pFIOLDSN7fkqHFjLOp2l5DYWEHm7heU7rfeNbCSOm5mUIIOCVOMGXPvnQXJ/LzjDa+U8dY8yw9eNoKR5SVo/QXNkh7fVsca2C0I1'
    b'KvWQL9MT45RyVm6vXim+uDZm1C9L0H4iufbNL4oG/984uUvc6uDkwkphm+oCH5I7j4H5si/pmEndLyT0/VekUuHMzfN0H9OjtSUS'
    b'NpsHtJ1iGB2RZcMKqNtkRQXdLJjPzhA1kLoCfTAGISymu+OBtklFEwMDLlNByafnJ0olJey1d3F/4npireQPFoMPlge8WSWz+5ZE'
    b'F7fejHuuiLhqblL/fqHhQQ1MHFgUGBf8lRv456UkMh7HXNSuWuKwq+woQUSkvl8S7ZULdZwirKwgb7cv748H4fIeNtPT5wsvkCRt'
    b'oQR2fSVvNEZf9QZlhSGDkXClCQlWhM6XMBOSRRtpGI2xa9lTYySbriSdLKPjOR9Xnnj407TzuzUlhep41pK5u50VyW7viXZn5zJy'
    b'ElpWQuULQYVJzfekgkLG+eH53WmqcwgnSx7bJ+hRAFtuFaODSFWwXoFxpbM5CFtJoCfnGV2ZpKziRB5j9vEu2pLC8Pl3Efnbqwol'
    b'70Xfw2sORL9gbyJHcijE7/PhhVhm5AVTvR+y6NZMwrfRe2uy/V6fs0uJRJrXTxIBsANo+vNrvefymP78bhrOxmmSOoiGHTV1kdAr'
    b'68fnawQS2SqCI8T1aX6erO21f7090gw26/Z2k8Q3iNAcSeFjfMrZmGjM7V4F7x+VzIK0PtuaVtzgkdWW9kPNW90ku7El9UlkQag0'
    b'nhxbhCFn9tAiYpk8A2h/rc3whGzCnuB33uWojt61Y8I1meKW03ycYhe0oHqNUOFCq+NdzYuPRISpMy8bNPpZ82EUlWPa589mEzue'
    b'cnzFrjghCZqTcbfl4bzSyB0K3sckAW9hZx7SRDmVWpUx623ukbq/ZA1o/Ss93Jd2Jy1iuLE2QcdY0jkBWNNFVkDqXdEALRJu2UZD'
    b'hrIlDxQ9Rh3XvXSBcUy/HltSpfQ53Xp9xW/hWuB+vZvsWsqJ4YFQswtxCW7TJSOv96mSJZL7SuBAIyu4za02g+k98D0DOzCY7sw/'
    b'Zhxd0EcEUGCGVsyuDcwPf0goFutH/od2qERKABMmDG6nGU8pt7dlBvT/bqcU9qTgy3bqlszDOiQrHovK1AUOe/oaR8nImaSnnUwc'
    b'Poh1MKWuQed5HQQU1z7n9+q/63y7OYTefRZUkG9PCJw8yXmk2o5Oidc21XbcABjf1YhNr4rEYiU9g+EzEMS+680Dqo48o8cUfzC9'
    b'LuZV7vKOrdrFa5+/Z6VQEy5jGd6AMAq/mvu7h3D9/cA4dllWXxMeS09e+wy6A3uS9/oGJ7wDTm1zAMeZD8f74jYITP+IUsQt9M9e'
    b'chC3cQaawq1reooRvpydjDXR4hMNeiPAXW7uaem9EMBvSbMdOgriT2/U3XcglJ0aipqLT9483kbxwcOxOM4cU8rGq2RoJS1cvluc'
    b'Er5W7voIIZQj7qw59QRV0d/Gg+iqcUw8d/TAjv58VnpQG7DeQl55b34+nQ9Vd+MlMDO6/OUr9tfG0b6H/e2Cwdvcuh3yEysh99z5'
    b'T5pouxxMxAK5yKZ6X7m26Rz98p/FDJXhbGhgKFIkR97sE6fkO0cS+C+LRlOMiNfUdD5rxhoUfIc8flexBqAwbj4MCQ+HBM7ZF9lS'
    b'ubJ9hSMAqAFe2xXUxOxgzDOfdcontsD6RoMcwvxGm3e/zEMEKtMptyzKq9AeswcRvW4Sg5f4D1CfxeyV8CXgvyubNlJYBWUPc4rr'
    b'8p/Y7A63xTwrGm5YTmIcgT+PaWspixp9nAxu3Sps5t1Bu4vpxJt6gu70/ujRgjm0h/z54XP2Fhy90cTHrgdn9dc9raDigXlUx47V'
    b'JL5b5bpjoWtOJvhVKm+RdADGlIglwsN5ux+deCQFoeNH7p/stjOSqMISb1+MrMomVgN+wkmfA0E6QqxaO5lkD6uLrjFOLXp5jDy9'
    b'0NBZHAKQWhxj+/3hcI4Wwj4MP8edMr/MNXvR9poPRXF7DzRfC5A8+gpwSV3hPY2+qqFOdukrBYiAr1O8TBCcw/NhL1MClTlD1lVp'
    b'00nXTpDQjhkXmRTw4GnfWqZXkSvyGgC1GDhyh7knQBUKiBZH8V3PYMBOBBFPFz3F8N/B8iZdwK6CQlISizaV5zQCO3w9J9aj7+fI'
    b'aCrScTSZhTmsRN/OANQpQNGChZ994U0LseR+xaA3J28wizV2C/tTdQwDEGWQvF0CTn+kDlE1g1cRf0VHTKlgU0E7K1NYYRsYbRu8'
    b'EKZP8ftPGULw2b3cL+3qCaS1Vx/0UMvNYQaGMvfGXHubRyTSLWU0uT04ozF+YO7LxTq8mLh7BEWOQCv8skqauBAuD968MrRVHOi9'
    b'sxwRqf6m55JhHkfeHSQh5fCA1YJ9E9IEsdyDuxz7PdL5Gg8m4L33uBqdgf8OMsZJaZjh1mcGSBWa6I2K9vcLwB2EjFw/RTA9RYkz'
    b'dHtzvPnl8cX4VgodvamHyYqpJlNUi/RQxgyezddIJ0Yoxu9lzk/l2QFQR0ua5p8HIiAPy5OZ/oTvRu8e5oeJWnWyuuav7QlsRpIB'
    b'4B6xW0ZZejziSsLcSgxW/WyEFwkFwxTBgumOEuTKCphuIXww58ilKN532iHNha2woqNJYXdQhfyhhmOTo2G/35HteYkQwBAngV8m'
    b'QnlnXy8x/3xF4eIM4nuH0gaOzubGj24GV+AZ/F66mQbScNwF1eYB+BjXqqlEk2Dd3EvuU6MRppGlNvJmaGbm1ILN9fcLTUuBJvP2'
    b'xLkm++X9uz7wGeDVeXyRPIQZaJ8fKh4cOF+1/g1PV+XmYVcStujkvL6buO2wRWfSXrCFVqyplGfm9kZ6NACmcJ+OveQXq+OLGYx3'
    b'oshI37k/8ah+vwcR9haLsfVB9GQAkXC+8zJgH4EXbbo+viICF3YdfzBw82CyucUBozbUFA8MMTMkSuF7hVoUdpnyYORQ4tkdAvz2'
    b'j4E+s4q0wCsfBJdH67/At9OZaTeYbEaI/mUhaIMqy6v3bR7vP8DBWWj3GvgQhLJmQzC1QUGysUlkQw1nKjbfsPCaR91gt4V5Smke'
    b'7PZaulfs8G/1of99C3C7hmmigRa6xp6dblzkPa3idl24cUGoPHIfFyTO8qnjkdJiTf7zaxPVLFmMpIZao8gwDWIt4hkQCWNAiDpX'
    b'KLNsVjOlAY78WruHeG4Q20QAYk4rOIbNFMWho3bPQdnPF51ScxaR1yHT075eft+pJA5gzRR4vJeWhKQID4DL1FGLeX4bA9jvE8LS'
    b'E3UDIvSox28aJt3c+l6WTYim3GTJzFhIBxzmfTJlpUgm2A47wjNEcjpeBeCnurOL8eB+fslhZXlnUk2zssLGx/KcqAjADgcv1f+p'
    b'SkKGuHwDzpUvIao5ihQMU2roN97nIq+9FhxNvJLmbGEiC3kijVaICDCvPLvYiTydLieSl/kwrqj81uMfMW8HLJ2LX416tgTMvaHB'
    b'gyMZMjYTnMEEutQhgUKf/HZ0DP111uAt4CdAyVyRpI479+D5RamGwF56+O+I4doRSRYf9WicwcquWYtq8GTXSbZpukt1+Mk9TdTf'
    b'SA2W/a++wfku5HY7mVAGWtjU2oZQSyFcvS3AmXpgRgYpdiAg6U38LrN55f5d0tsHzXXsUYSYAUer36jHKinoGiXlDPSK7+bvM1z6'
    b'34d54RG6ZWoj/qyNGfbqf359xDps5OmUSDafyi9Y5gFlRiHv3iDvIoXhB6xq2cVhkXi/P/A74EPcjJomp2CldCOt53UM+9HYSXrJ'
    b'GY611vKXfEo+HcYq9NsD8uDnHX3kitHLSOF2I4as+igKy5FvfHnEBO/A73NA1qWbuxr3fcBuAIsK0plCVA6hmt3EEWbwgYa33Mxe'
    b'u7KY2OlD+v52+roWmlmGnHtMKKVX/8+vj9py3K5MQcAwOKDJOCMWRYF2IjCn/weHEPIGQQCGb5O0tBVvZbfSq3ckf0RaxDFr0J7G'
    b'NMu1qIr2aSR0eQAtYCBCEgw/IqAWPo+ygQNAFiN6mEsGjMCzscocGaB2teH0mGXtIBbo7fqw4Uae7rW4JTObed0N3IibXjP0WmfH'
    b'3guNGWbPUXk4T2Wenm1hoR3pdwa+8XoquuqzUgmAk/gaH0UKizvs85s3I69LfWfAKQXmtvEKmgOLfVkAy3bMTInKGptcTSNVMiZ3'
    b'y/JXPFJ5G1HJz9jQvzBSmI03KcD8zTjIN6yAWZ36bSKUn3bSQwaHklPbZyHTKdI/DjLwy27JFdcVohpxkgBFmavoBkjfw5Rl3fuO'
    b'KVAf8W+wvX9v3A8gAfYpL3N0Ka37nfMGg1LdMLGJYY92NTxyxfHxmxqPMMiHy1J56Ybk60FUkvOqNBQPI0irYVXCkJvq6tyC2a61'
    b's4HlXQl6B8UQXRcxIzsOJij1H3dRQpv38atdalf8RyGsxDn7+yNNIe2D2Iv6AWljmQvmyq62ozWAqZHqP5bdZ4WZ+ZDNnUfcysiF'
    b'GIjica8SYsGIrYblGNy6pGqvoRkccvi+bfdUZjGAN8M7BYSTFjBOzbSSd3pPI1QoVv1/HhBmFxL4TzOGUU2UdmC6fSwHFs0k7V1L'
    b'd3O4Z8WCOzmw2CLIay+8maFmItUyhjIuXWTN1e13YJn/fuFofMG7rcZ+pJPTQ4Txj9XFdvh94EC4vAzil4BdyvLtP44/Tl02l/Ll'
    b'8YYmZQHwchHDkj38Uqx6CZSENWxxn0sQMssNbjEzDYThC/W1HzlSs9+7/E6SmzQj6YePvryfOiR34WzXkzTA3HX2WB9r4L2351h7'
    b'WdXJHZrwHSGAg9kF+On+2JOf47NduJMjGbJqqjgGGbIb6VZbAwKYlfNxcp/2yhnrvB7BZlQ33pbYxwxJo/E4zYCSKXtzPqKIrYTL'
    b'NU8cwYuuut/VEj0BKBlu5BCtGQmqmXXWcRoN4yazs4AvzQL0ZrwyD7mWE+FQ+LTi3VeiiuK3QibJTa7AxsrVTKHDmJxwgLY+X/I+'
    b'zscVGNSR27KOYhPyJhenAsoHEHLH+/9bCl5YRm+zXhUM/PcL0g9OPAxb7JX/nA6hNu9IKs3714+xebdPKzhsoocWdGg7Y3eM2wqW'
    b'GGFDdAbOaz51ooco9YYlFwSIhdRwe2kFEdqENxVPg5rYTMFDyXMux69razfO+WGbyae8Ymv1zhuGQWHkTBO/hgfk6FwPVEcI9sYn'
    b'i0VjZOGQSreUeN+T2kwTgxnSNpjLJTGIQcwJSQe7iL82ZxgLQHEmmefsnc6Kikgqq31Jlq/JJt09DeZoXopnAilsguW0m+OZ0yKx'
    b'5sODOKza4jU7SmZJyEgGW+mIX0UAfcPLzU42sqL5YwNqKjFyDr3e7kYeRZ9ZbeE2rWFuyhz0hUzlGNRhB7sAvLY82CS44kQyUsmi'
    b'sb/dFLIgqptpNACJmLenpamiYO1eegi5gnBUw/iFuGHcTUvU73YFlrVPKItlwoj5U2u7n+Ohg45Rrv7ED88w1OO8WP7uEl4K1G++'
    b'aQUJJcBwCyW52si+I5OCteYK4Thi3eKycfkTTPMLkWy8Q0ltbvT8OkXoim6+iK6uES8fZjFECBLEUoO7QwQZvii7R+756BL0Xfer'
    b'43WssXyQETQhYsfUQsePPrnLYWYwEKkfj/ywWIqBea15sbvvOaGORjtXB/z7URgdClQ9bRWpJT0B0N6U8ZxOGdhBvj+fxFf2x9wa'
    b'eb5FlZq2yZFpfjXbk5vhKSTJ9OqOWwJaOBOvcZwp/P55PJz3i2nBe/Jx3I9OztnRTMDvh/c9M09iy7W4eC8Bv90cH+RcsHGFCVjl'
    b'91eSUPXriUWSForOU9PwTQYV1Rb6f1wQq/N0iKNBgOCaFrgXU3peO4fAHAvBo8N8VzvgVM1uMIhZA0cnE3yQ6xseMG9A6pJqOl0D'
    b'b4B34Xj0uGRa7wHSeJoh1hLFqErRZBsRZnu6E/jCYa6PIRY4x8zmojGRdtuQWDoa8CqjYY5msMgJC74p4Gah8WqrUWnUXxD3U4Zb'
    b'sZgJoqy4t9lRCwmCidd8/JJx5XK3yxlHcg5FMQw/ZGyYu2gzxURGZpeP73uxYy9oACYDaVglljhyUWUMbgkJ0jdDKE8MEBhdm+Xj'
    b'ZxNhdgHT/7qKAh3/PZXsKl5Bgp+wY9yHIUbg+94pJORWbUay1/mUeWQxZ0EzNYQT8S6sGvnXsLZeN1tcOstqTKylNcLXFu3X+1fm'
    b'jeWidKhIam6YGiqzDRP2iKKcuMtU9xzWYoEWiW5+pMmhwA62DSmQQfGxBaUmi+X17pHpjkObUcl1ASLezTBx/CnKsR24NqcGegWF'
    b'BTtjgnliuwiLrBxjLUuhNUUpDHoRUrYOchXOBFVxe73ZbpNVw9Sy73hs1SvrjHEhOYRpsovzDuwQF6Cx84VENLJ/jwGeHGHMwZRm'
    b'kA4EZQ+y01tLzyK84bfj+ui630WMDDgai1dvC0G96WQIs6XVk674KBpIPDPvJDUaf78Cun3J9Qx/caVmyoHYjGcsOe1gvudWVmI9'
    b'kjR9rVZo+33lC3Z77EhAnA7mSkF4Iq7sXA+ktVzK38cJMqG4Jt86ix2pgBvf3Kn3wMUKcmW8DugzAL+ip359whsGxhdjVQV93PTz'
    b'rMpi3MOzLBvwWJWvqJ98KETvEVh/bIE8P8cALAJT5L1G/QzkIHqRLvHhYcNzHtbReni4Rxd9NuCyixAha7J9CRgW0mwzcAGqEpeb'
    b'VSpJaosey4jjDbg1ZoKwlUg574WnOsFCxERQeRG48P/M+Bd7A94NMJWw1ZjivC7XGTCVgk3HlkXKQ8TzJ1EKwDhsFuJ4v5L47rKW'
    b'NrXoJYWfBpsSIREec8YVEX8L6U5v2T7AWJw+latgozCDiZLneQFrk38RDCE8u7hw0ql54eHIyJJGzWS2FYdpgTUQnJ26dhozM/JE'
    b'OppMOc3pb9yPQjRUyfLo/j44rV2xnFg1jWeJKqc2WIqOMAncL98PO0JASz4MLrA5/fWCS3pbGfxAzN3wKBQ4RrTJeyQHCMZ3gBzG'
    b'AXq3ElZ5NzlADI+eyGIBbH++wNWANMMp82pJfk+FgDe0i1D1skl5PzgpNOMD3voW8CaHRyqYKxjJl6PTitN9TQU+A+8dmBHOyBjE'
    b'+TtkXPqEZXC6XU22zZhB0qPYQxwSibadN635By6A9uNrD4EiHLuyiNAmQLttlykQ69q0X2/BCOFFHpEWL4dEwhrGrjOc6QiEx+Kx'
    b'RLw7WeQbA8SUT1TZbvaZctpXONkD11RB0hTqFvdDThosMJJb2MqnkxAgPOGSSKzc9LK8nAIMd2Yk/qqo4uh43zse5rOvnlsOxv6U'
    b'Ze8jpHu7WcWx95ke8C1EbxbiuZzdzhuJGOtVrN1zkQXgR1EdGaSNPy1im2DL/T54TMoBGGgVema4gXCVk96KRJ/y480Mc60Q+J3K'
    b'vJ0K2e9NaATZ3YYhnJgy4XTv4ZnpVrEEMDILI22NMBNSuo5plmlQ/vmCkoRRNd6kRP85Irb80Ig4f0A/l6JNkXiO9dMwPQnzcgsa'
    b'AmAbfFzbR3AbUhmnrcSmBXAOYk5ctCG5FZTTErAf0sP3qdao+K9CXXI3M5ziQGEpju+yM0WagjCrhIsYTAikRz3WbsBvLGGC1Ut5'
    b'wg0oI2DRxEPey4mQ3BMy5OMWwG7o/bXTHK4kOScIl4oSxgpIVSHNG6Jr9rbv1L124rqiqBBkh5WuGXdY0BUb3eN6EjmEsHXED3on'
    b'2Z6rmYqS5G3udnz8Z3qTL5JHt4GQTt7G8mR4Rp6y2XCO2L2mpc1BrskWO+KKV0cPsjK1SvmmYjr4eZanc5npZEuCD2Tlm8pxTKxf'
    b'8S3RlyzpH8a9LRNgsQWaJtxSBOFUzPduAYqAZWB4c8Mp7P0VcMJGSIHJkKOBGn0mTEJGElL+9MeF2k6jGyf+XTlg4x4SKB03MEjv'
    b'q+TaeeNoCc/3k7D7ug/3oAl1yOk/MKd3xFhhd99NGCOxJXdwCEkw3sNMI6q9kia4koPExcfPcd++WEEdTyJpFHfxvFu1rE+Ku3y3'
    b'uA++6HdYpuPEErnK32SbfEngH2sJ8j1jAYipFQZgMWLibYbpUE2zWxpDnAqDXMRsQsGPPQyMauR6aWXLfcMWcfTMXoMjd8Mu9EpZ'
    b'SZi5W17Ckn5/NVIaNwyFD4fKxKZ+7fwAonEZmmmVz76UgJCcG1Ez727W/ko/edPHxeo+MDokVNVQTdNH4h64ZoZlQ3RsHipCAGYH'
    b'/i4ZUCxroXZnbJk73GLY4jXO4lEwhRmGcBbZSpfw9mA6fMMw1m4zjmJHCNta5g7+eYKqveSssx/9IaKFeU2Rn9c1OB4qKbST62oL'
    b'yLObDyDdagDKbTemXkN2M8XsgtVbvH4egnRoUSAhNW3cYo0HUQP0vkQsFR+4TNJiesSwtW5r2I+M+UzV5v32YhHcLEmLfpvOqbjE'
    b'jeN6ZIN608GGoGoQ8lLSrAnXcOc9moMNZbU3JzrjYEM4E5veZMO94UIa5DiwDFjk7rQ8sEOpBNX6VPXTZN13977UCRbBYLRgtCJp'
    b'uByH6CowCVzBpxEjv0GeDmpM1QpbS+nQzJHY0mrY1InGiBNRsUrGKMhZ0UYzgZFBMOBNv9slPqtlyZifknZJ1yj0Mqh5Pzzrl8+g'
    b'Rg7PriGWHw1z7ju297Ofwa3kZDYVoQVd9n8/xKdUopOtUUKRSTiInPWCYvPe2Ho8ZUX/FEYOvnaGRtmHdc7yr0Pw6ZF9U7MWbr8m'
    b'M+XuR73YuxNu0O8OsTAdySA/jSiF0iOGB/fBbsCMcnc2fqJ99aTTnML3XpIgB80ajD830GBxzTA7s0+kYr9X4DMCB4loy+YZ7nSZ'
    b'9c9zVLI13Kkd7yurZWdnIrZmgBVtF1nkpl0Cpofks/fE4jrT93V11gHGoatPQxn0kq+il5LIBbwDDmO4hyO84urZwdLvCrRK6iaU'
    b'nvfY3CqU9hVF/jpm/mNh2kdAfZxFCATHTP2MkYNxF59/MHKmquXsn1H41fDyGYV30cM+m9AqBlowKuQcruXVDcEHSz6FHHWvtxhn'
    b'ICu+kVj5zxfk/6amJEN4fk6FcAygcGgWv9pQbBPb9bw1ArdqyPj/u0LbUp0ERzKxZBRWc0ZWg/ag0z5ReTNTan1wm2J/sEioIU3a'
    b'dJgO0VvC31Gv5Hr3wb7XWT5oI3s4gdqUPtN/EdX8a6nDO4QfmIsyg3U4JnulJehAwbXtsQlPltlD90gdNHKV+6zn2IZZm70zcv/A'
    b'e/Aab1bIMov61hKXYPX5yq2v74bQ/OWORM3ibqpv1YzrzQwVfsRVQXlr7BIG9kwClMzAznQ52O2C9gyyYrE/zVIDgteKVErM7a4x'
    b'eGXFjFWkD2dTMQy7BzGCW8XSi8cHKrzXeLpIkTUCkd7tY0mQFDES8f19eGbVDJKmrIU//xPrDkIHCv9nlaEME57Nkf9JRwR324wQ'
    b'uEaEfoTyCIMqMKjr8e5c8ngkHw8O/vPfTRPBqFCSQmS5AZlV0lXRjcCxq7ITj/3Dh5FxRhQpeW4EavnPrNnNSNL+D//5712rbxaP'
    b'hDTbPywDz6GfmZx1NDkmMGEFg0DO5MxDcO/mxSnlc/N9V6390bEvcdqWDoFrSpekwt5CISzv20AasT7s5jXZRpqaMq+x4BMSg2gl'
    b'dqCU+G3XEGx9v+L9w9J1ny8UrVX79zpqaSiULbIB+/3nC1MfOAYEJ9WY+666Q4lJebM3vfO+2X+KsXs4BUH5hCxtXTvCK4SbvH4O'
    b'VhQXxZgjUgW2nq0nFT9PrLf7bypR9rIoDKrXz2+WKLCw5j/3az7/b78FzFL/r74F7BtMiDHFyZ1OKgKnor1Qt6/sB154AxtE9Hpn'
    b'+Q6bVyWhERcjPHn2P7+hQCECa9A0nu+qup8moJtaiYFSO25m9uoDJl3XH6X8ejpXmDu+dEmVMW03FmLnlFXIYnR0fzPFmw2bSlTJ'
    b'//mgdnsIw0Lg/vxn3ACry3Avy3JEyts+kfduw9LTICcPsbUBEhyXJ4JAIq4eH5CyJrc5iE3x3I72hC2W8UR54zod4vU/X3i/kzse'
    b'aO1O13mdf76C+I7vD5pCSqog4zH2m3DAzED+fKVN4SvNVPITdDt+GS9K85r2jkdjOl0uGVF8kLWUIrfhS3T9A+iEHDhOSCnFiGKb'
    b'ESG7h5//uhRaAOqyjfOvn5Wd+yXTNbjtsD+bMX/5ueRje5cPXPohgGtn+xnt/n/+vuf/+L7P//f3PeR1i63eXc7noHX++5PcPz9J'
    b'HmPJZPWiwAN6bYpvCnDcepN/6xY9yfr8wvmvdi6VOe7mFEdRI+/IhKlq1Rq9OGxFZPlQTI47J95/vvDeH1Rs5CyOsJOoain7b9Lu'
    b'tG8TryvMLwwfwOkaZ/iVKqH35r4WzRJdaPAmtv/NcDfJgHB+E10gyEsyBy+uoRLuMZQ759p9AM1haFJeHzwd9G0lfiBs3gHF4rbA'
    b'bbkqoiR+ID7eZUWFJmkO3vMTGqulqRAzcwMdKlgKOr6LaMm1LTgnejbtpDasg5Na+UPKmFmWuNX+l7rz+l+z2CeG5n04Frf57vMq'
    b'gbPdsjSvqB68LMuaFyulqDqN3X/3WFKe+J/fcFlVkmZVgjT/PkVcR6utnBcGSBeKyavl+h3cqK9PxDa+BIz2qjwMpe3qK0iP7/xt'
    b'+4Dg0EmFg7/i/tKmFQxyZub7VmLYp/uGdyoCq4sbUpau5RYBe+c4NU3OG1B7bKEogfPriWiyVg2f5UEqPKbfSRSHXYJBv880V1gZ'
    b'MZIfcxz8jt2lMcM0MbJe8bCOxuaUvA7Tj/HCEt+onvf3AevHdIojWdrXbI7kLaSkHrvc6aiGL39YUhTxROL5Ydx+HWrdf/6rqVLx'
    b'290mwUWWWnCGX/jWxzDLxIZ3Ucn4QPlYHkcChaSzFqnFhUiKqTJHIY8PpGlcSuGxRgrstQiLCl4ci03EVJlE+ecPYCT09wvoIWVB'
    b'zDCqj6y/rv1jK8WL0f7XF4NJSIAdy47u5CccxCAdEhPqbtMF92k3JAChI5Ub+9PwSpeZwTDa0XsVkOsyEW9/FYj+HjhBXP90sRLR'
    b'NGDLP2U7TDJqwkiAiYguKh2J5BXP+6e5/9WO10K8+7qPfBHA1gAKM9ips3iGH7bjRYCDNwgvGfEiDNhQwMQjQn8LqIfzsKT4//nZ'
    b'9WKMKX9eF4Rv9mcor3twKQ4RKUrEuD03WeAzgGozLir4223VlW/KuaQVF+N0m8kDPCyPLbU3pUCqzDflfT6LzzEXAe4i2mSme61o'
    b'suqiFb3hFmyb2Vki7UJGx1hutJucd5g42Wx12WiO4xcdA7/Kdk1mME6BLTZhwMYQUI3vjjQWdTazvT3pTTx07Sn3BoYieKH5XowC'
    b'gBug2jBiexn7t2dF2eoJk8lmlsnndS/chMvUn+3KgfVV0WFwfFEdwDrSInO7iGmDkEejgvFibHLnOZLx1ipVq3vpQz7IFICL0Mpz'
    b'81pQxQqVtKX5/VR1t70T6QEiQvCpJav3HN03BiNG+zFHEJIdRrC1yJi/NfoabJDAMzIHASdRnP89BgF6R4E31JrrxgEZNlbOXydU'
    b'SA7Ol1/b8eP+iE256RGsSG/OnSGoBmf1LidGb3wGAmASoNxC5FXd011MO5VXQq5h2JBtYDP47MELgBO/kRfe0P9DIHq3SvHV6ZYv'
    b'4IlURQaBcjw2cwNm0aTbsyEbjDUvNB4h9evvd2uLd8AvD5YxB3f2je7IZ2W7Iw7doewfyBMxt3Dy92sqlLpRQ2pII0suR/BPfj8R'
    b'KxFdgXrdOiFiXRrZ7MXJzbIeEz10fezTKfboTCoedItRb6j+0XVvGyhnM0v++VMMkL/z5vzrDraHS2AgKMF3skaX1RuIoOeEFGnq'
    b'X3fkWalSC7wK7q7N9O5QU9+/4K/9/ucPyHMdb8XuRppSBGC0V8NelSVMRxdDCJMnZNLgw0DaJdPcXqFZZlcjCkgzTcrcGeLCBO/e'
    b'nVobigBPDUrhIMFCd/QaxiEsft6svGs6Dh5Wl3c76YMgQQxUsUg0hXA5/36laUG/0ZX/NACcS16zWTN/pUBxvt41dMR62FNhqx1d'
    b'8rhENVr6gvbZdPa1Xd8foh97hQYT2RH3SdeeqLqTrryBX4Wjb14nvYHfGYcT5SFuCtd4n2W1PBEVkQO9ds+It8Rtbal86wvyjIOU'
    b'Xo1v0bQvfZeO2Q1zyrjBEA//NBAOutDoErPkQnOlfd5h+3ORQWHlRGstojWCrlgHikm0Zjiu0t6x5vJWjesEl+roLqDmQEKzTTud'
    b'NlbApTuNgE6bwZLHEiqsV3WJVz0l7P7hFWL3USOdhU63OkEMOxoYBMoNcdcCnDDYzlt4IKNKn5bWG6cKuhidgFsd0Y7S+O4y45Rh'
    b'KIf+0w4HIog/X1A6pdhL7evmsSTEn9PUUFQrvvV5fFmsy2hyW52aKdbKgCZPcgcFCBr/8Ulz47w6+RsNUVLFgub5Bl8jZyvzEtYT'
    b'lOkRqUBwfNAW9bSckavG9LQzfhw2Gi4KFjqCba7+lmxyOKJkuMclhYKG3Mc4YegDcGj8AJP3Y3nnj7XYtX4IFd+bFKdt3WhqiCU4'
    b'tk2Q+awMAJzNhklLeGvJ2Rbjk3BuUzDntgWUO1xhaqS9wxLBriqJbdr105rOiTnx4Ly/oBwYa5aK1YmvmRY+aPVpokcNaR7cdDbh'
    b'lvOkdub9UO+yaz048OxNSQrdeUi4Q80K3c7I6x3HcuGGLPahmGOzvr8bjft0LyebyR2euLx90/uK0OWIQmJOaEg3tnmiKbVE0apu'
    b'1otSbcsNJdqd38+bA8SCfeAfEyk8DL+sG2od0RVDP4aVmhK8M4jTTA4mYksJRmK5cVg7nwyeZD7Z192VOU/kRpMY5XRIuY9sizKP'
    b'HTFGLHtsny+lVOe139+4iT5v/QBdxcV0xhm97ukCH5cwKI+Sevc9NsxppfV6EiM7VLm/vIbTmUGKzCA3qgUIhnNF8e+Aso3cLdSj'
    b'6CBRUodnOeSod0CL6U0hSUqTh74gY814E2zPTZ3i7XK3ADEisXB0isyRm8CQEXAo3qGT+qWu3lm5zOZO1PWJs/q3yMkuq35a53kC'
    b'JcJ25VVdW/gqB53czRqKIZyb3v1vN1uXc4/c1Kf31e/R8naYVs9AWGXfbOMA6rp8FQQvlxyXGwEqrjmSa9H3IPYrseQtdZ/eIHJt'
    b'2ee2trOMoYg2EzHzzSJDfIWMgl6w+apdtJg/v4anLXteF0pyBEGqSzUQgEsUues8JttShQPNMM6eGrWJL313VZuh9meGXQPpMG7y'
    b'pc04xqZhU44ZAc10BO6iASmW98DJkTd0aZERDeQN5l8zQO/dTeTs2d93oEpYnGRxCsxgd7stTkXrWyJ5XcsgYVCHNupRF8ZT2HTy'
    b'NomJbIj44ZihrOVCYwOy6xc/CmB0rvudK2GEvCwgq/Dk/fsFC6UZ0E1KUAShab8P2JtrVTtAx6iQ+qQAE6BKh4H9kRWtZzgg/Dto'
    b'tFeN+w9PFLCD7MEgcBBZ5RvhI12B1D9G8aUHw+Sowq4J+3FcDrrs4z7zDzgBJ05PhedR7H0weGwBQYXJPcjuu5M9XFCHpyPrMJoB'
    b'hwe/YSDBf9DP4ibAco5436bBWrwsOG3WE6lh76wenIS88aKv7tds6OQ8xceeWnfYj+AjpjtXH1a3iEGeKMJFRHB5znZEYExENzv8'
    b'pnoR54p+23U+zJWEs7XQ9cDSgmZvg+sBLJJl2pyRSF7Fv0CsEOanJCSxAt4pC0ZINzwjWsleeDS8Adt4rweWhyq4B1uLW0W8xiYr'
    b'PNwCmRwvWv7esufHthMRRFy2DrQPn/w779EWiL13JOKC922keteHAB0vWEQrrl+6HOgMO5aJIgDCSm5e2P48KxoymL6UM9vRDcW+'
    b'F8kcrpc2LK8AYzIR91WLVyl72pAyT9Jsj9CfN3Cbs2/yBQaOR958yDRQoac342vkLoO0pXkLd+V2SAxebz/Ox9MVN1hCvnOyfC7g'
    b'5mOFmrFKRGtADQ9eFv1dsdPCrr7K9KenKRVavG4heIKaIK/5YG69GkOAuQkvZ1ViSVr9sEGnqbgLjOjeqtwK28zABibSamSiS6TU'
    b'UQ5gStTpLd79aSgkRxHFtthiwQMkymgXIwaq5mFMoT1Wi5oHvXo51Uc1788XGnADUlBek9QK4GjYSjha4bkv07I+g5YqqQPro3Z/'
    b'Rs9zYu3bZaSwcY0sMYsiRm/CKsLt48/zULjiu047Rqsr0hWR/8AV7lEYicJG81MzbhGckidf4qS+lpo9kC0NbTM03wDSWqwBwKrW'
    b'OlHoBswKzAV/NsvNbkkGoltdtynaCFm1VpXFBhl4zs5YHRPnPNop6XnKoLg8M6lr7F6BaRAkevEfX0F7BhisWd+27QNNKb/gc/Nw'
    b'abbDFonO/DhfRDmJvFxEc107b8SK44/Xe7ieYmu2b2q6348lO/2a5wkIG+XeB38aa6SnuyX9L+zEk+cJddjrMXaMlQiVMO1PgSzC'
    b'71cq3FOR47QqJ/Ds4OUdAth2iZI2pHbYsc6cwuOxiz0xhRLxTSqyJ9LzZsCkaOaupO2t5ECtr0z9JkOhhYxxa3n+HtWobhD+Dhd0'
    b'wkXHqju24gYHWe+6rmNYqBMiql8n1NfKBlyATKLImMGEFCJDF+VmBX1v/vsFjQWkAPWQHWpIwDosurpLwqqxyXQxsxcTxpzAyPLj'
    b'SjIkYTx2I2sHvKo16KJZMBSFWzPOa+8aOStOK/mzJ3H5RR/UZix90TlSvSPW8/XeZDzW8PcHIznYzfjxfd8kK65uwylbGCRJYB47'
    b'iNWyzqDHi5w5QrfYAHRHX5lcYKpfx0kWFiP0eTl+oBQytZ+OLwYFx2xYBL1tzMqOBx9zL2OQcXpOIHBW8ZwpgZFgAoHdzef4fxUs'
    b'W3YGHhVcad5dmsWREC/Kx65R+q7sN6eTC8BIrsT9/tcO+nYI8mfU73jiEfJO6ErTZ1Kwufq/HM4hA4Txnb2K1WU6DuAnoBznQEgs'
    b'QbPkGogbm57+pyMkdnDZ6k3Wz/yVrcXBg9b83qCdWyDmX5qJHzmIofravKOQ80IpxsAxkbwmWMWD9GgGiQJs3gkOlaEYWcVEFYzp'
    b'jSCOtEOJQr4ColsbNZMkrqwy3z/tbSBB9UfZFGE7unElPO4qyljKdPI+7xV1k1yf3cxWmCUQe9WBLWJooYgd9KGXyUmOmDF3bPL3'
    b'Ws0TphBD8zvhiNGswSmKBZF8HN73VFtuiGBRrvAahPvAzHmrC/NkUtzPjYiJDSwNJ7v1OG9gvrjnt2SM8iZh2fQNrr+f/2YNNd9l'
    b'MBzF4V3rXc5i1WdZ5j8QZ0+vIRMTxc2Kdg98wnxXxUDGDGI6R0oO87+/xmQdIlxZeRYboO3wBlnJhYeQrm4F3Fo/zNFMKOizLDjU'
    b'+rUimtUXDqz9jwH370BBPycKMHaQ2Fb0NsN9lBoPYuILDb47rMZbDQ0I4lqKfg9KC80EcgujePEPHjAYNz9mo4wX+Yr5d0pcW5ZM'
    b'4X0gPrTPFdKpQ3v4WdxjJHo1h8vOWd6jqA1erTmpVT7KumdfGkcH2cBC19ljJfBuM17okcjbG3CPU3p1MAgQQ3sfNpR/PhzVHZ6E'
    b'VpQlVgT4wFTcFkaOp6RDsiCPB4z8ggYwd9CLQl0D66C9wXWinra+xBlEy8cIV0LPwLyRz0X1GTCW9ow+DZ45reqvR4+Hr7PBx1TQ'
    b'9PNsBKAblfA8vYQfLBM7an2qEMVhzYH2S8uy4CMzFexIBpFxApYs1deIRWIn67OwBDh2Arg09MZFeyanGG1/g15DnWVx6zKhoa6p'
    b'eMFmFi34ublQDoKtZEgt7Kv5MFHrrGjOYBeU/TkX43+gnZCXmj+/ZoOEUXSJbSU3V0E8gj988K7ou3DKjOW0ptzuXB75Fn0fpCGx'
    b'Qim2+TVRNw6ofPdgZ/VQ7/hwR2fHrvgNDHP96OAK/v6CkZlnYCfFsxRESmGwwKo7aTykAbafoRArV075D8x1XZrzHhA5RNW9caHC'
    b'gwvHNojtfzdjbjOUx+7NSH9LWWPvmHvuMvSC15jBKSzptDApPPbneaSS+cNu8Ld64Fg9SgYV4cPYqmkElVX+Tu10SpFkC8oua2lU'
    b'OiF245A/06MMinmNVcSSk/xmMToD5aLhf3+pdbE6B3++AMr1ZlViVEd06Pr4sdDtWVm0Vmg7Bj5aE7wqfVeES8whPy+KEdPPxszU'
    b'lLEGg3GrrqS+M9jX0JvTfzex02r4Wguzx3285+JRG9vhuzy1QP19D2gIWuZa4frTQ0ko40oJzDPJkaaVZKFYZjMmjVoT5YK9QZjU'
    b'n1Q0BFm+fmNlSDTXrGmgXEhqcjS+o7KtLm19nUBdEZH2avORO6ObqeOelDJD+h+Z3vqwBxUP/1CXdQ1x89RMbYV74cMbMILwflOX'
    b'SUw4uhm2gV7xWY2afqI8JQ8R0F6RgFQzDlH+YxPHPNtl/nSvaa/xRtF3k+y1c0uNHMG5LaJxYvdZ58x0vIm7YLI6q1JUzPNKM1qT'
    b'sHR8DsjfB7lRPR/S6o3TIgdEDr959HI6QGbCf4HCcvjeLGQdZRZ6u27mFbahhuJSv/20xulMUkb3aM2OdSP0NmbOBg5FzRjDddE4'
    b'ww4t+IYvfvA4uPzlnyMt72CCVgWi4HdtIQYalqX2D19iBl+C5SXcUz9vZEljceexoBi3DfJLR9AfqNxnBjTQKmqsHvxztoZIzry/'
    b'xWTlFf0bWSikPbyyNRy2AOwjcphh2EqIUpIIvD9u6AJ+ianUwFg/nNJBnhCymXyc8/E+/lcPjq2/zI7zioYyTtBhACiglZ2aORdy'
    b'wl/9i2ziuyslSHLKSB2a5ltQXlCH4/fQQjNKbcK1y0chEUbgwO2SHDiaR/Jlwu2ElTx6lvK1m2PNk61GR4DVP6MTPSvO9JW2ygds'
    b'zdvV9NtG06aLsA9JwvfZrYpMxQqhss5sTpknuDhRHFH67et6EL4FiGnV4UTennfjvZexeWQeyCBmrbmDkSphWmwRy7tBYmOxXbJ0'
    b'm/AWpufCgdOwayoZ0AWd4hoGY6bpAKdkUKSdVBFptw1P6BJLWSBnsf7AQg8x9UKY5KogYsMgwqY1yVRoJj6ZcSYm/Kvaeg5A5CV8'
    b'nDmVuCZozQ+NSjx62+6MKTbkrHJmZDCA43ih80gO+YGUL4OBH9Y13WYN+PPkdMYq2Tyr7rAhgRfe3J3dKHZq2UO1KUp7CQ81fsp2'
    b'+uc5jPsZ6WX7c2cYhDPP2P398wX4G6yeyomiNJRC4jQD7jFKmBHkdY/hvXFaz8l89IgDpKzbMKu02C6l4uhBXMZ6o5/wZm205fdk'
    b'q8xsuRhNfBwn1IG+/AQjE4YCBpy5lmFtF1atCi4YXd6C0TNNRBbu7aoud5DT5A2N2gQS1/BhTSOFxeTjTq3yMcMiBgJ02yn+BZcr'
    b'LVuaKiLLiNzod6wmPBV+tMjYGayTwM9raNTEQttlpYcqlik4gtzYEDMmg7A6VWH9/fx0cDD7q9vfCbZ7VDRC53p4NvSlcPtRwx/h'
    b'nR4eiluRv4c/xJOd9p0IE0Tx8V753ZOYDWkaimdcO9SrZiQoI+n1C4ei/O5+h5tJVuh+O5piWLRuBq4mBraLZUyrTo0ub5EwH6Uj'
    b'K2nODzz2itaNHC7lNuvTeVf6RvAZMQwoeZA8bOcDKHWdGeeL/CPZZhHTvtIZF9LPaiM2thhZolBLJ3M8bq6lnBlfBS7h6SOXGU1Z'
    b'bcZKkIMG/sbojPPGGXJWNmyiiymCX8CO8J4rAGd4nhaAzWKUD6BZ2eL15EhEzCnbNDsye/35/Rg9siPBWK55mguOLMaGVWYTJZww'
    b'3SAJNNY1zbN1tUY7CEGOM9ZEnFs2XdksxMTf/rER/X8n5hvryWrFIYv6llB8N5Vut+j+7+jNvyEF1RLJTG0U+Au9ZjbzUVvydkSf'
    b'0uxtW2YIzeS3bRomiu6aNd/7iLCRfb9b7a8ZPL1jNNO5p2H4tJ2rYES1Rv6eBVubwg43LMDtcJ+HKXaKM5DeyQLIWhmMAL7jJj9K'
    b'nIe102JfL+XJdboRpOPvJzf6mpyWhqv58PfA342Q8+AOgaRduttoMNkLmh7QB9qpoNHtTmsYLnolf50JIpPr/n5SscBieBdBPG9s'
    b'ZUfAYldRoPUDxe4JBtvpgvyMg8vciTvTNpo1kbXvj4/wa6ty/xpuWGXI03aHCgXl3hYOFZXB6LVSK+NIudv4qwM9KXjBvVaieevS'
    b'RPZ4P0ULRcbA8IVQv+KngzWpgcdLWkhUmctnGrgTu9tVZ+Y9ZHNgKKE5BgY1DmlTx6Ouf384dOrQb8tMb0HOamEgiIaXNGJ9AyWz'
    b'/PByq56iJ90L7a7XFYjpTfCNddkyhj16YYKea4jeu8c85Fh9DKZDe83QRKMRWmRCBNUbFcY7pZEQSbvKq5tRpL9PSbmQMMpKNzmC'
    b'SG68U/NzQoFGw7I0EuGArZg0RiTCwDm5hMilNc+fL8jiEmvB/UmoFjyL+0fjKO8ocwKEsqv8U7fEfh/AD90W/gAr1dAxYuG5ThLS'
    b'NqFp70H5MQE0IncijC0JsT1IeU/ALRAoINevyCYmPXCYfN2Mdlhj37BpIBjrVVafeI+I5iy67ueAY8FUJ0O7f7/AshwaVCkRCM+5'
    b'Y2lTkjALJwcaYDazzB3NPw/jC9EHrpMxLjTafQ7nb0i+05HauPs7TQf5tFDLoun4+VBtb06bTyjc9TsHluckrN6ZavgejxGLTbg5'
    b'mHm00WNgqkMLD79klKTAS/vNRwZTfVJj5YNgTuAysBpnYQtU84hA1tMIiUyZjov79imryRZsHlB2R0+EMJHvFlxZfE+XmUIBxgEt'
    b'EMftC0V4b/IL8bkXyija7diHN7wrWbvpFRV3YKh2uX/Iguh6IyysyrqRISi4FO+WxlR6jkwP6wyhsybS5oFOnh9dGEwwqq7+LOWf'
    b'QGzQadmnDvVxywOlgd6EeN/u8h/081OrlxJuuoOh8EY25JR4h0XNSNPFPx+kCgM+ysXLq07IKxOw51Y0Jf0qWGaN7EpOk++DoS3b'
    b'LBSvm3+KaIFmnVix4ZtuJCewQEZ4jlKmGRdaeI7+/UJl+wAHrRhkxKlCgtZb8hWltsUYLKeY5aHm0KgJqXO2Ig31UX6BHyX8QZcH'
    b'qrH9p8nbHlon2rPoSlaKmWLeWFKGc8eA46gkeNaNdNjfbIV2IL/yeFjbpmexL5YMtRzvx5NCQspmRDL1u1QXHJ538MTeecYc51an'
    b'X0vIvRWh+I02oL0bcsfImwd8d8/03Fr4ITZDi6T+JsRreXyGnDwJmW1RDrrxWfC/+0kpJIOpeHoPNlwLu/1tDvFCb0mV7lGD1t9P'
    b'mCN11Sy+fyeOENndS4Laj7JYiKFL10LuQlEde8zF5K/iwpnRhO9txV8so6vRNpYQWlKocEgh+MM5se+HfdfNu5Nuy3Z4SnFXUouG'
    b'kx9v8s/isA1dVttiyo1XUnmz3lsy/XkBAWDb7pRw6BTwRWywU1v4ZsPqBGTqFUE0Y7utrVzH8eDfvkLCdZ0jVawYsR2CNagxhKbl'
    b'z7+tII0OSHIy14l/ClmEjxoag/98pYFGk7ri/qy6rmB4dIc1oC8AM9yQXot6My0hN7CV19pBRCyhRvvzKShS5/dPvPlpynN5RNK1'
    b'GsTKMyqxNfr7V6DN302OIDEP091f74te7fn7wZOzQMMJWypLzStVYMv9S1v48wVR3ZFplpnn5JVM1A4tumjsTev+nysjDNZwdHcS'
    b'IUaF7PGcF2MRpDfkQ4yiOK6NcGaFUmxldcm/Qsy0EAbJeRqGYvhUkpBBX3z9hoKgs9ySD6iWDUlpKy8pIG954YQOqOJvNmvNFgYz'
    b'4au1sR+Sv19oYka9q9GKBesMcrEXAWCZcIBqfrinb9d4c7lJz00TSqQKva/IN8BwZk0HfieSnwEjofS8sUjzNZs0QSKNWnN838SM'
    b'zIjdPCB3a8+Dlu/m0MyaE/7c8iNCRw/LdsXt1MT2ChE0NmpE51VHXzHA/vsFdOMAwDPKxlXaX4xVWGcMqMx/DWmqc5/f5fqOY/WG'
    b'CmofvX2LfTO0s8a85ffP+9YAGGzPJ6op1km8/UEw2CSOGakcSRmsdSfqvXOjwC2gqkg7l5CpXtuIshqB6geM7q3NxuBy3pUhcVPG'
    b'XstEWuZYxhK0uzeRWl+iVBhZMo/w71eUBI/ZudkqcnRYlJJw15L6h4scTL9YOZOph7yo9SSOVuFpJ9NT2QYjxY+LZ0pbdyxz0mii'
    b'Px+mvCGw0RgEpAZ3hRarrh2nBxFLiX0nNxPAK9vLEs3Ne/He52K3u44Pd8zrAZabmckpntj72Bp2xdCNbFRwuWNI/fH9d9MIpPn4'
    b'pH92TIwAw9tKKdiBd24M17hoDd9+S6ImkmfakSqgavmGGeok2RLL7kNOChQQtE/el1A/MCcIIUaTEuuNiC0CqUjmgMpyR+RGKOKb'
    b'8I5MELTepvVc/syrsG+bWWh0Cc+A89Ki0aWfkEAnqgjBCq/SrRiV9lBMfXjdyrE4MHL1vaTPvPp5dlqHFrQujpwRgMHP6jiMSTe/'
    b'T1K3CsL1e09P3gopde26EpH573CY1k8cpoipRoXmXFi63DHbtGrMKmh5ZvAIE/Vd/5TDER557HhxXq2htNdCeWO/Fl3wny+8s7Q6'
    b'UumZZwmOJGqIz1rBaU1kPvBkHKZV2AQ29dGfAAyOwOQGWhWgl+RsMp1Yi+5mChBN8RyLWBREeZAEI3iVJEDAyO0TFsv1w4deA7wn'
    b'yPd1sCs5xwNPOqpquHe3TrQN0S3p3g3XA1uWk2M2m6f3ne0vmIQwNlaUN24pUFH23DVZxUdm4q6NoOvdW5zK9K/f/JnlOC5dL1zy'
    b'S6RZOtqz5EQJEW2vQmRPdQ3GoBzhEdNKkBgwVUCClW3w72euUYs98PsjI6pTlfslHhER7TNJxlJsSNAaREB8vVmEnF3MgN/Jb3GI'
    b'eOMH1q/ND9E/X8CGjIjp2WbKXTsM5+FmfU1NP8LdOtKT4RoS/b/Qp0BnqTtWs/CERWxuhsS0a/Boa4ScvWpNRtCewWvH0D66Yllt'
    b'C230veY73ewxLIF96kEOCljoKrCGJhqiRtMkvw+w4+HkOniue7qEW9ch0azXdBX4LxPPSTDoiNh4Ukir609l0/D7AyD8o268Qjqd'
    b'pMmxGnX/6MJ+fi1QHQTMQu3URb82DoS7h80Hykbw5hOns/KnZ50j+mwoc+31RCcX32Qp3zyaDCi1WWSdJeT8fMocNLpQWFCfauxV'
    b'2x0xx8ZWf+1hMbMTjhnWqk3SpKhV7CFbeM7BZCV9ttmjEzP999dbuXJw+WdciizYLsu70LdK/Wi0SJvfO7L+sn6tAlnPhlE3g9tw'
    b'YzG0DfzlLRJx6L/6TtgZS6CQYJtTN0Z872+YIaB41eUdixZOs8A5VOZwWZr4EMI4im5cs6RssLycvd8MB2eF4JVJ8A2trtChnPEN'
    b'IZwvn6oQIyvc78O5+JAQtqc7Pkjm+urkeww7Q+VRYSNwy604LqAKPtavuYJlnLPSP1MHGLFbGGmDz4C5Oyyk6oYOqtjnIfhYlr+r'
    b'Btdzy1Ji+zGWK9XPJywl4uWENMvwtARIDqUtmSHVHH7SaVfwoAMUCjBWWBG/EsxBdw1VwdtJfnCmUtEAz7+BBC8A5m7GSiWpwUhe'
    b'Wl0pf+iwwPBY/exHoJuOloUMBwaqxI8X/AlniC4lZjEdtYYnLQvCzhShpvP1pnAkVnvZpuNAjxfEjdpV8XbuN44Ykh1s9IxpTDuG'
    b'wgxnpeUKfpbMVxmqjkpCS6XtMacwzCDwpiLQtEezTs7yPiXaMYUHAdvX8Hbo5DkSCtE/2IjZ9vp50RETaf7azWybUpQsfedcRxhG'
    b'x/UtStAiM3K31T7fYTbVbBgy8WUBb1bGx4w/+vkIbQlRaBOWO9Qo4hMbJmxFY1hb6K+qp92qrVIeDTtvP2gd46Y9jTw2hGTwOfZW'
    b'YqAjSQfALYrV319vpSdzK6RbJmpZHOGiWGHF97r8FiMeWhHurfPXrXFMjzSimS2ucMNKARv3bZwsmY8DrJw9wsXdiEBerLBeBIVK'
    b'w0aCMYdbJ0tMyATSwrYKWje27KGMmbTXMxlc7+p5/WIzVyzs1P9+L7jfKFXxVtebqssn5A/MIwe8Ypde7tbfnz9Q7FtP9Igt6jZQ'
    b'sOmnwLjGuBmdGZmrWiBYsnmgjlV36kXr1VERtZ0X4e/nxD0IkQPAMy3Y95JdmQvPi0S7pbh9CFVsSBrsYAIt2qvrWBLEevbPv6Ci'
    b'Rtf/mqUY/xCFrmloKGjSm1rh1pWVRQtHGMCjGTXqzxckyTJifbTwb0LYa4UsZsgjpvTfW08r7pClguAfY1QMy0UnwtLtxJE2Q2Ce'
    b'wUJWbqK2bjNcrubSFiCi50ELCgQwh52YAllCmSySMoT15HsUJRilnVtqSZIcnjTYdSm82DAE1AXruNT4yjb3fbJGY1BZomcFIr+h'
    b'puLdgA/WQmsqGeaQP11QRv9+RcCKCEGen8bFVpWg41GwXdw93BJn26lm2VpjRj6yPqKfj0ysi94EG5h5AlVo4+6KgDIhI/ZyxTUo'
    b'vtGA6zJN8UsVQpOAT5bRuiw/7r2lu55ouwkSVvhM8Arfd4zf0k0hC1mmqFYTOmCghI5Wsu6wR5nlD0ejCvj3zT1pfaHFQzj/bmGZ'
    b'uTmEoGCU7dQ93WIYUPUTJmmI1zur0xYLerJ7UVGfkvnC7EXTlZ/VNj+2hV+xoEc4No8HRUqsRzS2SGZekxhAMp5Bkx8bImVkpC0+'
    b'd6EUtF8KMMb2hDCdvMouwcx9pln+q5oHnWL9qkwlbZMtfgrjoXeypG7pGNs4D2WfuN0AUfjHvTAAXNMduf+BsQK3zpEN89qr/n6y'
    b'arrZedBCfeydiW/tsc7tbGm4m/Yc0XWTZo4kv+YZopz0EMYX2ahDCHPzA9z5KrJcHrR3TZRmJGknKhIg+7irpNsRs30/eeoAA1HT'
    b'nBTPHEJHjCivGgUBg6CpH8Qq+nKEibtbshe7s0uwc09SKwv14XD+lMc5LULs8MVqJL0m0sr0Dm3DzxeBipdVkuV7sdSHLnuuTfYg'
    b'VpP9zLT2QYgV4T9shWpoJmTRF2xllsg86J1YJiHbJLecuPx6IenQM+XUkS+SW3orJfGr93miE5iJX5HLcWcSybAuObRMsTnhia7T'
    b'A16ACvh6b0DdALDOxJVz3ZGL2y4PjpHRkb+fpNt78oN7h+79N/nTPdewaGnwMciihSjoVcwSJQomza4mNBNCpcidfVrsaWWzg2oz'
    b'ESrs0FZtNxllf78AAIUt48lVCdepmQDZlIcLZnEfIwa8DO1lLTDMm3BokQIPZ0aYAKR2JAPuVYQEb7rYX50lBi4Qu04MeOty0JZr'
    b'jCcbgTJNv6QB7/VEUFFmDxtd1qKwIkOgw+JcrkGeg44vBvy4GfPeWKxSmzODBLIxvQDGx8BHgwvOYoyWq0wXeCm9RA3Dp6SrPmY3'
    b'jhIItCnC6IjS2H25k/KSBEfgVKKhlxXXPC2A8cumtANOxcAHWqAk3fT1uPI83IFmVcz8CmkAqe77/cjl/zfFkSklJzw8VJyggOvB'
    b'Osp0SsyAEHOgpVWyWQIQmOeb8PA6hqCS3VODg+OlSwPe4uVJSQ5e7FUUuhzw8NJo2ZljQtfEYvqJWvJmih4flVFzWhtBw6PeyOPY'
    b'OO9Z4hqt4WKlWq23EFNtET9zwr6+spd6L+SIA4Thja/eMZXcaLhLz1w5PjtYdNuXuLXwLtR6XN413kXLb8krkQkLp5txEwxlS1zs'
    b'0Hvu0fsuh+3SZNgB4Qux68gcpFO0iQnwAIgGxVYw0Uj3uMDUXroUBlf887WmHL1cN/KfDBYORkD2vguMei/J+yPXLRtIxGZCPckw'
    b'+f1cLa4ZTqbnHOka3IxXY7QsU/hHMcVHa1XhO7vrK67/FgnoG10SeiC/lz4TvVwp1wD+hVSNi+rfvBjAvTgWS4lz2406Fkb9Z+8I'
    b'iNnvDDcHRwdFkgzeGz5pWDuDA0UKBhpIjtXwjpuQUywPVoQ+XJHgSH4P0JLtxh62XjSCiHbYuztKyXtLcxHLXzQuoGEmWrEGChtQ'
    b'GEQBBcB4e2eluIGfGih20dSkKD7YF722zFMtKT7v4iJ91LFFyVIg8pjzg6e2kZVVP8cXPm014cPLUZfNdNnZTRVZE+6IyuScWt5P'
    b'DUqJ0Ol37zdvr8AF8OCf0V39eQgUo6PYkmOxBmrRK1v516gcPyW4F7B5CncNoHiQsxOdE0USgG5EJtHfLwgaQnVT3cpMpnyQ4czT'
    b'w/ghbBvJKvschYp1RkrNiuBsIgX4t/v2lhdJCNsDS90xLTWrRvceQPOHp1IngMXD3Mxko0dvRKiUyK7bTYXojWgeP08+Uqfex96b'
    b'990oA/aFDO27XywftsKvnDMg3Of1EQFhvkPNRtLhfOMhwSx53cr9ouLf1YHLZw/B18Bqlm59fm35hJ7nUi3SEkDVd/f18Cu+2MnD'
    b'HEn9F+5a747dJZhJSOFI4C41lzS4iABvjUwEbIz8yzYbGvZ+P2blXxHHpU1ytE3z+1domjAho41sgS6BepZ7Z1QbZiMUl3vk9oQe'
    b'HkP0m+EPcvmaMeQjuzQq7ddAO2+eTTkjoG0Yhoal9ypAgfCJDdtdhWL4xAbav7uLUrXqfGeubNuTixiLSwnUKZfZAFIeFF8rBOmE'
    b'AHM9eVuNhL9hgdnd2ZqoqI3HXujNgaxlRa0HdmDH4klgBkQM/JeXPOXmQ35rq8TmeIlEShK1yVR1bLAngqzeotN+3wU7uGZLB84N'
    b'LA7Iqn3ezO2jR+kGTblrttxt702zYyxVSKbN7R5ZH8cI0klqY0VDdnuglaQSQqFxpgoD3e8Hb4J19iqAui23c5WnVZN9NBWe3A2N'
    b'owi9v44A62iBZPxZNQOeQJCuLLfQunkZ+vsFi7RZ2Ha2lgMaxPZy0owWL1Fc19PV5/04Ltc5jPMt3A2Mg8TsGibpfKLIYUN5jAEy'
    b'Nusl00NwMyXqNDJ2UdMf/lQLpTuplFBgatpN4XRejPoMggTXnRvvnkzZXV1Usent0C1M5M1olypFRfjPihMk08g3+Zq5HidooGmC'
    b'uJVC0yMP0uniTu4zsBIyf+/nocJMNFtNRTvS39PmyZxciUNAZnq0NGwNSAF1KJt2+Y1/8OHKCBXgnw/SgklIt0I9dMJaH4WjLHTb'
    b'h25rWM+MyFf0gUStGKj3b4iIXNBRlEZPMxTzP80P93w1haOXo6YMzUSvQfdYCMWtxZoFVtwn+DseyECWGyIBH8KwV4C0n1s28kPr'
    b'DlLjqxrM7t8Q9t4xfErKt2W7eIGU3LLhQHjcbsfcj1jK3R7KHw45XNLweXp/F/8GXrzhhQL4TbUM0gA3D/LGddPIrooDfY0Io6lL'
    b'gTV+b2vqYvsJiWDm1AV/teB/m1OXUuEdv2bjQV5o3TunLhoa9CRxQZGD9yq97/epMjTrZ0ZoKH2O8s1cCTIEaLDC8bNn4S/fR6yh'
    b'C/kPmrrQqh/uTd/lUWE2U2p33yWGLhEQ8QUKAuTr3/HlXblmQz+4LVFSQxiHH++NlXpSGXefkVNYBQ62SFYVJKR2h1SI6Isw3lj9'
    b'8/9EDoC47zdy+XhfRO1dPXK5XpkQ5DISMiLSxdNr0Mgt/M1dPSCXQuLll2mAzRZbBmhpuj5AsprnfqAMwYJV+FeYrl8lUrcVxCc0'
    b'iqC9Jqo0cqUlKO3pCDeb7+V+WPJPQZdEUvYOYgDEjUNuTwBJjKrN0x9VnV6B6ASlJpIEYoNormSaJ7kHVQB9nCkI2yQyRsJHU1Bz'
    b'CZqJEG4eDcTP3NX+foTG6W8EnWD+FqWoKcOreEVTKWKAKKbZlikCDoVEWs1Ai0gGKW6Lp7Ua6OxwcoSgx79f2P9JxTf7F0OHmhJi'
    b'fzJPYMN12VrFqk0hmCe1qFRzZI3/yhKr+db9r7JEpbV4f0U71I7nxKAxUhoP96WP/WwImCb9vDUBjtOYXuAA79lxYe7gapN6iELR'
    b'WeMG4zdUfkHJxFNsURyMB7sIdV0sDLt54C2FAHH5DY9n1wgHG33hS5HsJwTPbNF9Cc2dhwC+EEcahChIBzg0eAgMx4qkJpg0MxRp'
    b'CIhJ8XF1skgEkii4sXAzOzvI3/1EH4WlEbPPGREVRwrwWfXG/k1C9TZdfyiYHOZr3Y5VMchViHMafYLhLSsTyl6Y/v95AnZzFiDv'
    b'atE8gghez4GN2u4eTCsAtde7EqnE85hXekWdkx8P2Jpn0srhCpdKlyfLNLuhehsejlf1A8C+WIYtVPHkG2LDUdJbqlqe7DohaEKX'
    b'g1vPL6OzRQrhQlvTYgxs+GwSw9idEXU0KRw3Asd+iuPpKCcjrfTzjkkJj5swNGM7o5mS629nBP2r7pO7zasfRiiTjUgN1ucBYe83'
    b'zmbXGN2aGXIBdDJ8Q265M8rh5FTCKPL2XzsUbKePg1fsbkuY0dJ8Y1ZxQ3RZIGUZRoftnWzI+4ebFsXXQk0PuRQNM6K1kt6hGOiS'
    b'pLFOVM+Oj817DY1Ar0M9dekksRRGJ+mH53Nk3Ph6MLQHHR3zFWJrT0KliMBxbLGFEUMlt+nF8C5Gg78PzQwXuTB86cKJhV2EHH3F'
    b'PU2hYxDr4Qf6zkV1PEAuM4r7m3GNNy6kN5g7zlS021tMqq6ALOPfrwCP0j/BFwgojBYZNCcmUbymuVG/KN+hQkmzB2Prmh8cGSvs'
    b'I0raHxd2bSeC56GCAWOtYO6hMX53kvFLxVIvr5e7PcK3eBKQ3DPGDq0jWqV5gsYwnQoVPkYLno6HKiwcKa/Ikits4gs+R0jsIlDp'
    b'9zueUuFO5b9FsnZTOSBzKybO0VnShZd1sSBdLIL/n/bOLMmVJLmyG8oPm4fFcP/baDtXBwCvuotSwmKzSGGK5EcgXkQA7uZmqlfv'
    b'4LRegArOu2pZoGa0DU2Jou1jtA0oVO3gVGHYT5ffbtD3oPCv4hYjLLqOr49o/NmPApdYTe6ELBrhET4l2kmxnnsLNaQyXH4I2eND'
    b'dv+6ScI6MH4tx8WeiGMK2S+Ol0hEha+iLIdiwCPzPt5w2DH+8YJ656G6fn2FpWwIpJnGg4a7e8ieEu/eY1SQk2d72uJ0pvlCLVi9'
    b'PT0ILV5L4dsjJsXiPPScV2NyXavbG+Ey8xbKXRHXzQyGqY15Toh3Ja8bwPyoBw8jw76CNDrVD24HgdgRgWRekTVjrSlweEic7OA9'
    b'BkwkGbaV7SkdMkdJoPMy/2hpeSNUCErU9fvBSS09J7zsaE/ZA5AA7NyyOllrb/Ekm48RJ5O/nluWkprgsZpLiNrTAlrswyu1p98X'
    b'0lgPmI8upyMY6wFx3PS8Hrlm7YO64gOOTWgT17wJ2NQQYBZomUFpX++2yys5qFdvU8Dqeq3g8P3xAltUQ8S6U1zzDjTy4CyUXv6e'
    b'yE/fY5h2JXgbYZiYDe079cgjbdnQXo+LpNsghd7pM5CJMbSLDHZs1Gh1Yl/DqPItxxOgLLZPS2FUvq0x8cHQxI9bWUNQc6RbQcNl'
    b'330Sl3StA2u6VtPbkQBLTJzD2xE6EhWdrzWoQkWuXkmLJyl9avgbHe6AiiCUNdA0Nv2qwyywffOQnys1OTii6TSMFlfj4j1L8OQP'
    b'mWjQx2InwxsVo/URwx6Sg1HSBrdUGdi82eKam7dzbWXHthkMnIO+kgl7VIDv08vIcKQNztdNEHMCDxyYMSO5Ne85ghg4fd3RIpEs'
    b'egJVe/cA69LS0iRpifdZXFsx/nwBcjmWZCHHwFqDNhrgKmC2puphnVSDkhg9MFH+dLXTkBOAw3fbM226KgFlVLcLANZV7NkI3k2V'
    b'QL0E/E+gJsBmbyNW2tvY1vqIeXD9YypVHMUFcWNcUII+OnBYJHJrBW/rlUwbjcJyk+wrI5M6LdUEIenC+fd8yXne26po3W+0sfT9'
    b'gLL143PQKhZcDnNwaGo7AiSPifXBZ6efNPuDXoLveCq32MYbqX0rTsAmwwbdxNzDJgv/3vSw+LmIhsjS6jJKXL5lEcmCidSpny0L'
    b'91TLJdJaehvQ5ZHb3tZyRS4uvjs5Nvh8kpRzYhPrIplFPsr88wX2doqNVTNBBen6VhOTnrWgpLXelruYJjgjuRET5RT5b19i4359'
    b'RnmlfXZ3nU2ufDVRSAXAIXSvRwguxgG9+T1UGPnB/6BHrTbxGsHmpARTGV/WMJEHEKWOmDUYglWP4vZwIQnaNx5Ut4Q4FTNfGsHt'
    b'80owY0xxzEx+yYVnFOH9Pnki+K6EaqSuPz+DiACNYbfr3cWeXzwD/TNBoJ4uLY7Gcv58BQs5tqcYG4rIjLv4WXultOztGu8vO1WC'
    b'ak3pyz56hEzx1uEC1czSDA8fPUrpAgWjUs28b3Hj4reGL2JSn7/uiVGftQUs58Oe/cdtw9DV6O6xMLloNFEzCBbzzxc2ridbP5Lw'
    b'CteUeW4OMC9jyXRlpzhEyPat6zEq4RDrek7X9chR7DB+vLboIPFApvf9Dbq0zkonetGbNx9hcO/egzrYfHzNvTeN8bgnODIkvwLy'
    b'aqy5TWgsuiKXtYJYThmm9HQPw5ecUOpoCGRjeI28S5OKAXI10hVL7Ocdmz8YGUQzo3coyrFUaDs7hkL2oiEIwo1hz0Maitwx/kFn'
    b'NP3xm1pS/6Yonj2OCWQvycXBGeY48qMTEx+4OlpYDr4/ybns7qjSAH9dXQP0SLTq9TjZi4MI8/tlgjwtJwZgxOyuaECL8to8Plmj'
    b'qCV6oluZajBIUMtsKZWvJPPOMVLl8/uC0Fd2Fk/clj/VUFreSZmPHoUPAewwMOizf/NzIgeAFNVrixXrKAD3mXHQW1WQ0RgVfcsW'
    b'1Xy9DRwzTG0MZseNrddJaQrmJFitRSAUKAyhyJE3QebROmYASy+KKmOXG3yMSWAGVJ9MAXgbYLfCXslQhZb6WlycpPirSfnjY3XI'
    b'Lsuz7sgEALNZfhGFj4gz6fnfACSirO51AyHRw/SWmjUkxuVgjbSI5NBIo7xm1g0Ji43LD0PYGacysb135Mi9kfx0AgGGXs3KLv78'
    b'aOm+ZwtPOdeuaekeNj+nng1NbCgg60imxs9t2urYmGD0pCW+K62CNsLIkLSQ5F0cCOmQKk5fSTkEjasrOWPgjceCV2JJ1mbW95pN'
    b'cPHRFmUVB+223djx7luLEJ5/PJtf6adU+cDoMLKLrQ2D0WLXGZiGSm2HOQxSC+KFY50dyAGeQ3A1jyye+ExiJ6mQtUfYBLBC20b+'
    b'FkSM3N0KyLfGME/3hlQLpBkx1hfYgp0YLs5EFX94Y0tuwC2J1BL7eK6fEOQFXGhGfcKP9XedilqQRICBmBqEVbPfqhqp0gcM2fem'
    b'RSLW/eFZLiIrqeseEyl2WAEmuilN/LqYakIL7iq7B0Axhbaabyq2GqgzLONLvC9EPzv3r3bN2Cr4PFCkqi9wQ3e/v4bJS1hvesWj'
    b'LZh2qtvYtCk5N05KNJseMQHtCTLSmf/2+e/b2aE75aczVqtmITaUh9rWXjvPSHjB0U7LrQm63fgQO8z1OwZdrB63odaJySx7Wgic'
    b'pu7wmbrlc8rDl5yTt+0MZ/ss9FsQI6qrMqDiNkxBIq1uAZFV2wDYh7CbMt1zpNXR+76Hw13QBvEhuGfcHb0ppN2LDPKDsjF9fA1b'
    b'z3lEhe2mbMys0zh2+T9XGYQIBj3Jqb7wLGqMX+FPYoyJDDQ5HMxX8LY29G5IggGZdFmxLzMRmnmGSZ+T9PsevBVIdj2ExnSzEhJ3'
    b'LEZOwZxYVU5OkLCaf/eJcaOpiOSch16NKrlGathRSMxxNWz7i5WKG0NsWr9fy4NqhJpei3HgBghrLiKvX+MjwkGmdSL4rBlHDOSF'
    b'd8NXDll3XaNC5TuQ5nBNCGbso+0WBo4yK+vWTROwI4qbEZDUqmo/ubHnNQKImNH12PUYC0HZ3D4QG3iiw3mKeRh0hKOQkvC2gYZI'
    b'xM/H3QaAqlukieiyVHfvSLUxLlR+BCPLdh4O0UZPWbplnOkUZR8u9Fcn4nXY6N9KtCHCQZIxZABimhwbNFTF8LrfFTFOPDJyfIzJ'
    b'P1aYivf74qa9Thvfx1CQvIWJcnUHKgLhBQvPGyAIYK+5WkRH8HvVzfD2DD+ohN4yHAZc8qOUsmXrtodMCUoNglJrifpRaheRf2b0'
    b'PQTGvHXbbRrEUkVeBFv8RKwsid2YG5UYpHGWyhR+xuJlhgU8scL4Ufo3XDOzHcb4GGP4QOwO02cchT863AXhPmnai1vDXOkzh5g2'
    b'h3hrB28Qc3Ogz+AEgNLmi5Xys7qZD/0ddqArZN9MapulXMlwAba3t3LTZYxMpB29O0oWD2N8NJA0cZE5hsuhhz2Ikzsxmr6hgQNw'
    b'RfETKbT4oTOCtBpOKhsMjD1rgdVIMiKe0GHa9fvBlC6Pu8Eo8wv4A5yYXzAf3PkrsPqrzANd7CWjkN9tJXByxN6KndUhpcDXM5w6'
    b'sK+Z3qLwhVy5pp0V+Sjzquk+Xkt4nZuRDtnBd7I0Y0LGXKFx1roPMoVRAT6faT/6fdtscSuAKH2t0QrISS+WMtyJ9VZeq750EW8Q'
    b'pHB9kx1d6uyd0sypxAlj8IjowkT4rbIZBcEfL8hrFxrdTqUmdtGfPZartL694Cq6i4/18bDqkcATZQaZwWBvAvlL+AvCuSYlJNKR'
    b'qdaGUcBEN0AlvwJxZlrcajxr4EodHLGHAwYWDLOHjamMYqvmlzt6l8Lm9I71G+QWapruvQ9t8igLF9UWCSEqQ7BV96jHV2de0mRL'
    b'JMNLUSpDdM/+uORyU2dHfLJYjsd2Oy1lDkTArBsD3S1icZ1JScC0VE67N4a3pERUs6wzJQLzjDpb+jTrCCGnLzpp5hkHzklCz+jc'
    b'Wsp/eaLIda8zzU+/74UcWEhNQg4YySFQHSE22YOsKQiLbDHtOb4S3/KngrGoI5335Si9pKc17qasXi1XGuwaKGqfE17OJ0AeO8xy'
    b'MQformASzaBAx+grpVNNAa7lC33edsTDtsZ9wd23BdOU0cOMkOYKUz2faFOkD43zg2UANOl5XEu8iQt/rmSKnvwgRxzvqPwxYdju'
    b'wvLW8jtiSFN2igEZKKT7thnHOxKPXtxOyBgFS2G8VklejTdfBWjT52v572SGG32fVQhF813DsyPEW4Rl9XrRNYOWhzwU1XGX1bd7'
    b'odkEDlEnjO+oTSEOci1uqI6Z8+8a0wl4f+wyK4KVaYFw9XnP7IcxsKEgUzLk+E2RR6AZ4Uz2HgWiT1f9hOp93RKF6jExJTI8VuLb'
    b'3xiSbxsuWXQazA9kghHriNofs4YVLAJZnSIBCogQPjsOwWknDifz4sid49tF6surmXPlMeRJ+0MexdfgLZlof4Bp2fTCI2IcPo0T'
    b'BhRNo19bi7yjKQZkj9RkQrtLC9NesT+P722wvQkVqrZqUEBQmnQnAl7FwCvQ2Lc+hJmNuL0S4Y1ylDEVLzSWV4O9fjHjBb6+JD4L'
    b'w7ZZzNG3yhRJO45N+rWr4aJA7kcLiPrns1nOKdMi91aGZ0WQHdNxvaAHdApoj6O4qYdzK1VZIVNYz3Ays5XTNKJJzwNYqLuv5JSu'
    b'AR87ciegvFQ3GpZ3/VsPxweWtgduU8AbS2YA0Lw6FQe2kEh836O3EslNqqzv4kczOtItKz4WGTUHaaGk7m6vMimI7+jGmmIZ3lce'
    b'xxRGyCLeazhNZq/eIPPM0N7MP1+Q38qU2UPgOJfIh1p/EvzMdZPyB98mS/b6C83Mu0I2oKpsd4RD1ZiOoDTnoIgYN5KHkmEF4ojf'
    b'mmXzKd/x3Ryc3mLii8aYKU4cwCRPofwcO4BqPXHFnTphKr5/zGjLgeu3RKEJG5EDpAfrGLnNhAXVa3oM7rUDum+jrYgZz4yOeCEz'
    b'udDxzIUtpkvVukUP8Wqn7sv26+NrAoL18bCoIFYczwBBXumtpwDMUnxC0ona6rgZfnobCAijnpFxCUTEu84d1w0O1OkOn56M97ni'
    b'b4VhrIJjpxH+jqRZCMDc5YysNqxwlgFpWk8kPYWIYmtmjmv1yoQmWVx64KcUEzQxq7nvD3cFiHEFha9J7WrJfhYNj0UFodFfqLRX'
    b'd7dqD73D4yE7D9RYIc+ZpJSVTEIGYrk+SsPBUSm4O+JQCiJk122IEax9NvJvKBzNv8hXCmj4PJnS3YjtxhfhehzX5JCfBpApElBx'
    b'SPNGhFuXTyn5ErE2cH8n2vgksoxkH91y2ixwYygHRjiTYwYKGjUzFJD9CJV4bGuT5I9wqIItRjDo9Im/Ena6olnm+LjA8sjcG2co'
    b'Uja0qrGGlEO2GBCGLywDfmyjA0n8ufA4OCoOrBmtXdvWxWfe8+CPOAJzYb1i/0L8FmY1w1auCjvcaBTCHeuOEd2driEET+qGBMYA'
    b'7udrJfQqcWYnUZ4nZ5vdOjAOYPY8tl1bX8zM5pNGiRkLhfDf+Hus4EtNJAZmGDYkEi6YfAed9PXV0H/N8qBb7/d6+QgZhJf5FnaJ'
    b'BhnFKE9WOQnlFKS27jbLLFjrwcSwph3r+AjbrH8JlsGuCUqb13q4QDbZBCeZHuxvey6NEgZAHc22VcGDuGJCLE8oBxNUxBNflFGA'
    b'X1LJgoD/HkMm4q2VdB7F5xHG5MzQwZ9XhCIiGKSTiODBfdR2uDe5Qhc0dfRirnfDBdpH1IETEwqUGdEbQwPVk1mF6KEBwV3dKA75'
    b'910hr/AtfnLKTto5vHe0MSqcwcZSDHKN+lbLFdNSFRgzWNDvrML1ICI8OkcLRoCZ4QHQfyE9JbpDTQM2eeJoFu4Y4xVAbPD+EnrH'
    b'+ccLgDtv/+AAu7G5DhLvamYYvkeC3KqPWRappBu7lb9VP+IMjSa/FccmyVzqru/Tep5K2fDSGo7Ofb/enSv/kqDQhq9ipXYyAk7k'
    b'gTfCmbbo17m8sbHzbEJR9xUFtm4EVC10YMC7OQokBBZuRJBq8AEjmWJ9tCKvf3j7paGBct6uF1BxB1JJIiMHUM77SAbDT+kkUgmb'
    b'AOerFkjle2SYDc0TxrocsuAPdbVEKtG/ypI3kErgDbwp03wSDUphGr0CqSywNQ2F0mlO6fGuUoLoRB10zD53y9X7fQ+Y2lz6Y6xp'
    b'QwjJ3cVQIkDztzMz4PYeU6A5tEZMRIsXka9O37of6do2GdTdEXgPwSVTSviAKheix+pBDRpg08m2em86d2sS8XbUCAVgbLqIWg5t'
    b'02FI0J1XIHIhY+ftGjVJmS6WHD22ZAyGChmCH/KqVwbMGDkqi3tS0gIyU8+u+913CN8lCs132OwVrBxoc7TtsVaVQvVu+ghWzsJy'
    b'u2ThWeWNiBQkBkDvJm6G2D1CTfRo72X7zhLh+ZWuNLc+R8SolVxNIx9u8/gow9HvK83EWf4br0rTCSHixsZM5M5riDIUFoOKV+w2'
    b'b5rwEuKXrXOStXMQT76z9LR0hOaP7Lq/NJnEmiF6jXW7UCwwldzRF2mMeEp3biJ7HxUClL8c/0BUFKuuZ5f9fQuU/gk+gAVN8Cam'
    b'NuJ7TJKkJGHpkK+RQGGMbdTUxUhyFiRcsMr0VGrBP7K89fQGctc4l1tm8s0/X4BGTp2wx2f8yF7FHtIy0ryxc7nBZFOoI/vGCY0d'
    b'W+GAQ/cBJLvbiIMSskd5P0S0CEy5SGM7lNa1ZVN+EjWbVqGMZkkcXMIi1WN3D17xSuBz2BwSUaflvfeIMcB4B8TSSEkSdbLmsFHw'
    b'SeUhur5Ve3vYEkwhq8513Bp9FrmfnNACb4QSol9Q5r7S/VVl5mOuDqjQgL4jtWfrjnrCBSwmCcWv8M6WklDkxYXE45LGvbylPU3y'
    b'Z/GAsk2O2gENNESvLB0kv4CFXDK2q8tYNhIwWJOwGF8V6t7T5B0wB0XKECPJn9uxJfp5yx/8vPsaxWJ54SPk5B4xs4Evqk1JWKTs'
    b'k2/ry5kkNLYqnW+UstS5nFLRgR/ceqfdN6lJfl84ss6juthRzV72fWTYM5YoSm90Hrl3QnUeWc5SBL6i/7eclfu6a0HLq00ISvOB'
    b'OXjnmaNGyBO6Xfy5vLlqWMTxof24Rzq9LC10imgFFDXDsAf9I++lr8CPADFLMMymzPfe4RcClPdw0X71lkRt6BgMV3yezljk4IDU'
    b'wnyV22rx9ZSxyFLrLj7hYZ7OUzA9yk/zdGGLJDTHMT+k1Tw3gi7fc7c6kHQuVAX3MnK/yewhZ7TgApvzdIDUAjCQ0ZbMPl1dr5aM'
    b'cKT3edNjH1+wC9cqvROrnFyqn8g2T4csXpzF3D2M4nNHxO7Bx5lqKETu8Oe4zm3F0d9hnLRpWj3WqgzD1jBHHA3QYbsdz7bXjoqB'
    b'JJBRi4NdPOATqub55ws6lfGTnjlBh5RHIER6KQLFfUQpqIFe0b6+J+bDTRO6OiDn20iaRemyM8Ydg4TXJozosrhhLI5gckAURzMW'
    b'jq5XztenRoYHfKMtMr4f7hh28MDPQJW2mNvLPApNHtUxvrOqkjr0QjAm1STbLNyp4Mseh9TxONjNUs6vgkUIY2wWAGMjSnkZFXNH'
    b'UR06SDR9z2DgAwqREVQf/I73hDI63C4tkRks6HHraR9MDYqp8K09c6iYfLaYQOJHycQpHfOQLU7yqm+YCPH5SSGImaTMbVAXx876'
    b'tj8C4YbBZGbm+n1XNGScRGFel6OqLl1Q3kZ3q88O++zyrwzLLJb1w+SphQcjDtVYl8bOSjwHmq8V+fDgwHJhuNF1TfNGHh/TD+xS'
    b'jne4FjGzu2Ljg2oJLq7YtXBCI2eS2LyTGntSaralbKswZfMlTP4bs9ru44CRn5uPDdlHdQqlHpgVLhOO+IngAVEwJpJvlWGiFlTK'
    b'V/J1CV4zdpFn2VnKVxmFYD/hLcMP88t8FHQBPucJSQKl12tpZhhac6V4RC2dCSEpufClxBgIA9BBRd8C0SKwCjQ5j3p4cgRzJHEc'
    b'yzmIIv1jHEoD1K/1cEK0CGHoPsBzw2vexGiJaDHQ7umTRoMAvydNQ/iYqNbS5ErE8tOTKrmVGEd4WKICEK7GTFj05y4AYAHdFwrh'
    b'QEW5E2wCsZEymSMPIT1ndaWPZcHq0Idn+jYVI6ApN37TTp+Tiv2DWmMHfvX7NQ4fsDZmkHlxU8KGtaxM8GQuXJPMO+hPCJT9I9Bz'
    b'5VyS/qP5XJKHAD3UCUv1TRpRvSOgeKrosiKI70rTVMuNvCymt9DZYi7JwiTUM5wfOllTdxodRJmgk3OwlBAuwKpSVv0IpR+Ol4s8'
    b'w7TpU7g2fsbTliD40DsXTd7JEtR5TQBQAO7vST/KhG8fc4imrPQVzTt7G93il5zZIvMcAxdLjnjxUxJlbbDG34F8W+ySjDVkAhpa'
    b'hSZBqAfNcoQj9SZRuMYu2QjIozHq2RP9XPSt+QCEkOVOopqB4/1Ncdljl6TtHjN8jZhTTQAAU+uqe39nCcv5ZJe08VF4Z0l2STDL'
    b'93CquBYjs63mSk2txp8XYCQvefrkqBI3bIZuH33zO2QqAtzM3kLR8M7K7ylRyynRhbLjQSXUsuzzHlSyOkEmaXVTq0a4sfgQPCvV'
    b'qTt237CpQIF8whYZ7GWfIPtWecjCkvCYYnYy2ME7tkJQd6UlxRho4895otzU8YbJ9PSga/CCOUeOI7/esOY6KEcAq70XgRRCsEjN'
    b'E/Ud/+/BdCNH0WNIpToj5zoLV6c506yGcfzqaTRy8LMb/n3Ndb6ukVDNOqGxz1xIyILRyriQT10JbOA9U0u8bdeLOw7lijpo5CCn'
    b'E4DrAs0qR2utO6sMNNqBQ+WwCcfk0CQgvbGUfLR6vd8O68px3BEP+p65MMzuWI5RNxWfZ5PhtEKLSetKa9Zcg4AyaFnxrjguupEe'
    b'IgQMGEn4OeFJi78KuZbB5REL9v2xM5NIgaFVna5xIesaniXkG3cVXXLnnRb6J8Pjol3QwjgBdBhHXKN2vs2LpLPGmDw2LzjTzNVv'
    b'AOsVF3Zp+WPK/fOJzZEVh6CPDgu/KpbBTh/Sd/UgCNrbMoLvzyuo7OA4DbcEbMZSW2QFZjQps7Jdd/p0X0Xu7erIO6NWEC+GRLGE'
    b'8dIlu6KGq21Fe0uLElIameO99RWrGlD4FYEkMwYR8+eeqv9+2wRWVjuOVbKDkWYG3Qerb6jXGTH5Gtp16p4902wLsrKTqOMfL8AH'
    b'wnRofByVpsztjfqu1hp29pcl9zvLOIkzLQcfXilGvk5e2d74SJz+BfLYcFvB9wvQ3U5tB9XQyHZuRIeoMmZ7LiPkNdvIGI4K4REg'
    b'PYktbm4UzWGPuJNXBNNjrpp0DUCMA9rmpzGi8CGqQWLrUGA3YxEP1UGQomSuXkNawzXYWOBHF1NEw3CBgw2LLufErbmmmVi81VlS'
    b'XPjHh9XQH9pG2el0CXBeTlSiFo+J2VxlNwk9GCy/Ij13kC0BXfCJ3y1MSES29na4KfuW3zk85ls8BmadgcgXNmoyUV83FyIKjKbE'
    b'89whOWRHqnAq4xT/vV3svdCjDl5HsY7f1j65SZY7LN7GoF7T3/NTmxO9DHOjhsjR6PeOcQc0UCKG77obuolzLqD+aSGWxXBfKVwl'
    b'qR1EP0/ZQAWy1MXdKm77pCAfqM/fwbskezCnzAVOzJHoTX84lRDUc9RP+sgINWfxsBcFjr3OtIUWlgYXkrhT26GowBMK/7pXLXQr'
    b'n2zOgRB2flod+PZt9nSSwJpr2AjDFBidB3uF7aG2I0ryaNH54d2j2SFvV3VjAJkVTj8bcjbkdWjWmCt5iqpvziEWRvb14dSadjya'
    b'wiMaYfIWue/2zK0H/m+2coxCfHmXy6osw5O2fL33jXaIDypb5FjUXbZCrvpvCit//7wcx0rfom5Lk1QD7Js8gKAMGPdegyemRsUZ'
    b'cJQfYPHLQ8OpNuhrbuTCVmUBwIoxCyD5Bmgy0dM34OfesuApVt5yN4bwUHQpIsGZFjvED/bwL4NBRnoAEvi0xiucfnXFvv37AhAo'
    b'ykwCQxOUx660ZvnJSAaT1ITkW4S+Hi1xX7SoUhgab6cowYTfJJDZqr1K4Akg7q/3QL2/FYMj5G7nhLLW9FTiJnthKuR3uWuBRnNm'
    b'xlnTogLBQ7P5tdiaCmXa1jWKdsIzMt287P4lWzDOgx34/GDEe9M2uJOM4Z7/b1kTnzfIZQ7qJs0UENqMZX2vXDZMSrz+/PiUGJAF'
    b'2OSjh78a9mw/peFpMn+BZxJZxGj+YDmX5A/DlDx9RhQxoYmLXHqX5srCnX7Jk38lZ5STgYxffZH93Ap5k71tFcx6xaBeWUiUoDV5'
    b'JSieFNaeTvmXqthqfVYmpkPtGuuYlTkR2YQCX9bUINnD98vxx9ewF5ns1RQ9EnlCFKgxpITMM1dvn6oYvmr6QlE4clqwKP7IHXK/'
    b'gc6ooA5HwZQ1D0PUzWwOFgTobZqTHgByIO9131kPeOe1/UO+ZXjaLFfEyqWHEKPXMd00lX3rAZFCmBQjMt2vcu2BJAEiUWKMJJoc'
    b'wSOvsIzevcuGthWjANtCRYZguxKIKDeh3PJRwFWmU3acmwIOUZHzJUwBN4BxapKKIZ3KUr9/stXR1DPTybgsXObm6OvGaiUd50gZ'
    b'mb4++JyiUc4cSCaA2NyNdNLHQAEMqPSglnSIloUcubSd/bkR7IKlKZrJOiARiQ/CRICdZJJAesYuykoDiMQ4yjS3QXMJ26u1oY4E'
    b'9emSSXY+3TrYylsSt0czp5woue1kjBpulm1+PDAQLMkzvX/WKUY/yYdCfPjec+oulYrCWv8b8/5o6tkD8FZ0iAkUvBxrmmkXUTKM'
    b'6UUdfK3ChRg1J0rEZLaw/yFP4RgsKP3QltbdnXQ1uvb5jXf9bCfQNTOMG1tRJku3Bj0KQyVh6pnPRu51Mc4Y1tqKXJjLJB3QPXG+'
    b'm3ak21iJPMNprBYbK+Gt8U7OnWOlCl2jqJoS5fPnU2P+NJWR0dOdFKYMEhz7GemAlcrwyTEFjSa776yV9kCFeDQ3muxYo4/bTg9y'
    b'cpNqD0g3MQVmKDgw1BEgAsclAR12Wpgz1fc9AZBC+vlK8/vhh6IAv90r5CPX9LUlno5KdqNEX6bs8JESeIYT5WykJIegzJ/Eg2Yu'
    b'eLdBhRrMOuhzfMl3fJzs4JTsDT0tKaGh4sRmEQPCND+AnYkZiC0gljcxUsbcVRf32n2UNCfD3+hasMX5Mo6MsBIpoc9w/w359EDm'
    b'LI5XEQfUS4uR1GvNAODM246RFO1zs65jSmjNieQebcucf8iIXglONHkeOt8A13iymXiyHEyV6giR4s6cryI92x2pYH/dONG5YYww'
    b'WLrob+uKkBNOktlCM3dQcFHE5USKYPAxDAOWao7qt3TnBq4/P7e0N2CCpPPEcsc6A71hqwm/LnCAOVbOrCqeD3K3Cu6+nCGB7D5B'
    b'q+dmQL0qrYYeJbNS8OxA1NZa5kpjsz1GxKwimqhKG04EDcEDcooS4MPPbWP7hlPEvm9nB7ZshFsjiJyBtb4a5CJIGjE/fSev/PXG'
    b'Tm0cUjZXXEsrD2ZzdLwF+irrNrcZ0wSKwxT2QjRpQENy7motRUsgim262x4yZI4R58rIT2ZqzdzzN269/e+69XpEj3AVgZbe3L2T'
    b'ApPiEXHS2F5Ae6sxygIngTcZ9qmysDDW3DQwC5/OYAQS9bxMnhTxdnIgPzXMjwZaHlT2JXM2tjxgq1XYS8GmjABhtXjC3V4Ca0oJ'
    b'kR0+9sjOHQBjG8eqAwvBGlUx/B6y31bJbg+9IwEdWRf/flrqwK3n1rQYFgr0tqBBBvbcmTH1btCrwEcJOO4owwuyXXiBYK4kJ4gQ'
    b'NUEcB6TIfo2WorCfRfDPYbwCPaRnsAt7EpyYEy5eMIVBcMeNirppmz5hGSHo6PuWIX3CG2izOKPI1vWEWWc++MXIG5J/XbeG6AST'
    b'oe8KUR7qKZyHV3C3MbgeBLYH9xUIEpyup0lcI1CAM2ElCQZWAgFILeewanWWs05kd4nNAIdJGgJzi5jXfrKsDz6VsC2+nOKme42Q'
    b'vrkybqghryac+zhvcHJGMV5OR2CMjncNOT7Z1uxSsZOzLxPKc4OgRQICNdaNuRgBNVCuegnrOFl/e4I4WzmdQqke+Et61aLCJfgx'
    b'sAsMdkjBNBtsmj6MNS2Ywyx/GYYU875w019KU+crGodbu8knFhQtA0SuPQNJRmbSiKgYJW1tGFsArKTgmbReUoti5+54oxC02YNu'
    b'8PYgiqz0nzuKpt4ugumOzTOzj8kZVog8Mp5QQ6lNMUhEwIlS+/fGmIiZ7MRurHQxtVCMK3MrS22iVdBGeS+oCQYDCveyNiPgiUdd'
    b'yZXL4f229xGafE6Jt0o+o7OKfBsJTU0+zB+vbMp+MWiSvgXLGiqvuctr977Utu7bIJeTOe9XMIQoBRENQQwd5h4ug8HpcmQ+3yZI'
    b'at6wNqk2+8qs7A77wbtROAWY8HVLcJY9E2e+N92qoqfMv8IuYrAqrvUV4BNT2Xx1JYkAyuLrEkr5RKlhHuVlBhAob+gEL6t3Fel2'
    b'9GkIAtKwHNCwoce7Km8B1XpTFtPE7xozaFgb98aSocg8uItudKZ3MMOb7W6a4mARAtac1EpzAwdY6tKIrmlISfv6RJEAesyYwXUC'
    b'YZuwuZ31tGxA28x42587scX+5BzfJYrpo2H1u5opK8VNCMOHnRaJeizdoQnWBrkm9UOAhWhXzdpQ8xD6LSwUo7JmsI35TfSOcu3x'
    b'VBPtqd9fSyZDWsJ7ThKuAPQsabDOIUdozvlzhtfd4qTKJ6x7EwjhFR5zlspaPeHzJu4NyNAOYnbhetmACyxG/hmGoMq67u0rXVM1'
    b'B9gg+UEbDli4qUYpaXcCawLzx5rrt0IUbc0K0gWatbEHGaeEdd2U/dDS4tIYj27cnHlYwXA9303uSYMxHYvNSbWC0V+XaoiQyuSf'
    b'z8w0gDMs0+EaXe8dPmEyB1n6C42yYoj3+wrjAmZv7UOLURqj9IOJatTXMOBbE/mB6F4OkreU8TP60AMcsd4Y1hfMzVaYSJERCQkr'
    b'y+TfW0aPyCBU1j3LKwR4JdjG2wsVfjwI49mpjmFyTGtewnhMiWMlVfx7XPrQDD8lUgvf/BHlwnsLdPNlx6b7+wL+629lNOXX5xhv'
    b'KAk7Nlxi0miKY2GDHZJ0+qfeq/rCvogp6ZeLd4H0nDhl+LRjMdWHj+1d4GahjRrI8eCEcqmmGLNVsFoYpCxG31V2rtEFYgdODe/s'
    b'7iaPMthvPqOeiiRQ3otn8tJ5kf82d5iBvmYLoWMkpQIHv4NnYb4TxbCQvmKSEiuGCSXCQz4avwntng5mBd/h56NathM1S3PfCXmb'
    b'Idxlpj5iT9amC9KZVMOtUetpa2Vg2MCtd+0yExh+HScGayeAjak4qJ6yGaUEvBPBPVIUPdeUS2ankHq7n5sBw+tVR8TMmtzONInj'
    b'Sjt3k+N1r+hrEXXByA0FHszjgDaqIujamEm1oQcotp1Y6bs0Z9oxpeOtMWa1olPtnxpgSGmhlHn39QqISoYtPm61jUSZK95gkNpq'
    b'mKQdEA2Pt5W5XiFYHhPCbO3e9uDujmtKihTxq5MAoc5U3Fs79tUxLbJXtlSS39dWog7eyFXCLq0hImT+5gwdvHOwKltZVUA+I3ai'
    b'3rClIsO99h5iRjI83mb0fuUckaFIruZWnJ23dg2+GA6PwcuhCITobUwdjfEwZm4epmtzPJzLtqNPWs2CZN8Wnq3d76el5ECbd1wy'
    b'pQWOPJNgH/vbLPCDlz2GxiW1uBpY4OKa0S6FD+mZiEyg4WGU6p4xXU07UoHhxsqEvA7oS68cyS34YPl07zzJLMPeikFi5hFsUsSh'
    b'GPR0tPq+Yei8N1hYuDNvdZ2vhmKhVd+1QcXfmjMcuhkueRSaFW2dyHjd5CZa23JhuMFZJKP6raz39vrHXIByAle6uzMp45iF5klV'
    b'I0XkvC6FFR8I7wfaiGzrlGOHI162dZXGtc3vHMcaeJ2G4NOKVg3KO7uV2YQIr1sHuwd3BWJcRkxhd+7jlE2ve26A12FlVg0tEF7H'
    b'jvre4Qrt+EWvAWHEpYwEf7DmeuJ1DTYX4EzgdZVj9tzQ4QzCIkjN3onXwe+HInciha/IzL04nagNGrjhoz6tdJYB9s8lpYycd69C'
    b'3D0Bu+8PDlLLxxbdOZY+PuxbUPyHe/E+LWd1lCevhIBb5sNv87OfRmew6oNGELf7d+FtYi+IrjMrKdOsPZVqpLSc4ab34BxFRrMj'
    b'OZRg4hhet+gElxws+/h0gr83byvXnpjqeVNXxhshuMzrEfV9xaxI09CK1N/SzY1d5AqNohjnx7b9alhwDnvcPXKL1O2SKUcQKcr0'
    b'ZC9D7ahn3/ZfErVDi4Et3vyYB5L/F5w5PCHwdl51fs2trQDhchG56qTJrTjut9BjvCIj9XpD8ojjMoKCrKxFtQrvVBEuwx5V8Wc4'
    b'KZQW4xXWwWjhGgeEoHiS5ZYuRJJNnGimUYAFXNDFY7YXLphKs14eJYxq5x2UgMEGTGzV8wOUeQSO8TbmukdkF2nSCod4ZrPYMVcz'
    b'/xRvFuFU2GhU05afiwBRE/scmH6frFM+OgtoR219hqSI7fTcthdo2oz5NTm+5Mt/ypSFIuI2R6S79Dk40nmUn9C2rsp6rQ/d9+eW'
    b'iO77Lg77Qk9jhCX6RzVZkkCLd6E12vPFW99W/iqxYVbRKjkKDGAffFkPuMZ09ZQkkAWqf/M4dYJlSN59z0jkgDSlTRSTKNkyRWCD'
    b'ND2YnSqOisMELFtUMMVE0ixbtc+QQa167n+VDxMOcZjVHSCjtzmgzsgP/R3OsW4waDaxa7kGC1YQreYMLAMJ2Xu+bhgAvzeJiibq'
    b'DgiXvOuSLoN6RCHszUhuLqQyN08/VfgRpDGQu0w/ElfmlRXLEbiNZuQClIyoO3gMCYzUY3vePVk6TC2gT1U1A7vtBHqvqjH9vjZP'
    b'taoak6XqA+71N58eUBc7zPebbQdXks1Bmfzamp5Qx4Lz1sfp9ZPDK93iSWtgWOST2O4MM3w/1WjaRvkEZALmlNPCJ3NX5Xn2mVXF'
    b'7+2A6YZ3NNdiJfGH2TupRB5lQ3HSkD3XFXVGVZr0NY2SZihUrnVbSpMKDSKQCTaoWURPyMo7ZygwmGYPu2Kjur22e5lhRxQaPDjn'
    b'rJIUostdqD5UFhAM66v0mQ7Vb50T/uGOqyo0cHCD6fsV6OvwMecFkbU26/lLUOgGTfaymZQIQnt2uAwvUrJ6iipeC4iPUogmqQCA'
    b'r0esXjqxotiT1J0z1NpWl4qZAVJDIoJ3gK9lgJe8SxQWDBoaBhAjOkCx+3gS9dTIdJBH9+YujHfde/JXlNTEqG9M8tP+jbE4Bnih'
    b'upBGGBVVBgTjhHaZaaZJOomvLPedGZyYyL4GZn1MFOgZRE37MDMk8Bp2RY2ZUTiqz2ey17BShxL8gYs7i7kWCyzWwv25EWJmkFLd'
    b'IzYOZgYtgLrcGGw3bHovbdZn2LfNkTUt38ye+Ky0fCMvc5wefq2vmgf7nRm59McL+y89K+ifwgt7Y2Ab/aKIGuwbNPkJZFDor75n'
    b'EjWAV0qq0RBIMSU7GcFUXYwGD+aU4Jr8havT6a63V6jwUm1VHH6TUOaUcBuuJNATJxIWNYO7IS2r688HGNUx69ElfAlSZzEqAHsr'
    b'/QER2HtFqDCVNHOESI5Yom1Ws7w4hCYC3r1LUjN7hHS/ey0+S5OKATm914//PgNClnj/jJghkLpAWFaCh7OBaW4Yr1aRzVoEanb6'
    b'eNy56gdmKGiGm5vNyJ1gAB/uPOC/rx/7I2gM9ObTPmER8EbdSonalBKnez46jgew36+NWLTkfm5JweHrzPdvwr4AyRO527XlEvvj'
    b'BfqTd06fM3v6DnK4YQNVEyvDR+oVHilwfE02lrf1ox6HIfyZRnzycMC1ZGK63Gn9QIa2O1y1dePMe2KJkXuBzUlYHKBdaj0Q3rrl'
    b'crTvcIT33Xnyv81ZQnWoJlBuPqUBBUVBdRamzILRVE02mwDBqFP9eBHCq+fpmDOJytBG4LwJN96SYy6NTPomh+fnM3AuQydGox9Z'
    b'sGiSIdn1KCp/X6BAIgAK9/LkQL4zijbxus5WphmYbUzHpATHIqTtTpEyzynGY+srzObrehopcvHVcJqkgC3Z2Zx1eppX4gzACDzP'
    b'5K8/JFk4936ctHfp2NZ2p5PYcauT5s6Yzf7xwrZ5SWz4iiOhlmFTXVlTYt90P5QcEvCCh6hRQ3z/Ox9CVs3bVxtup3TXbnmJQOA6'
    b'P/AvvKJq2H5Dc68OUNHSg9ffhF4p/6wrnoY1FDzCIznindlwmR105Yw6N4QTaMmxPZoRT0KuukH9S8VDgZijaoLNTASH8L2kYUdt'
    b'/U05J1X1i3FOf5OE868Px5aG/HCfnNcOCE4YoMWeh4IJumGQahqwqqu6UQGxi35FaRKn12P6hSCNZ3p+kphKy0EXss67zb9CaNPX'
    b'lRa2Kq/fES4ujTHD28NiPAA4NQNl6mIMlnBRpVK9JrN0mvhwvMLiwMYWFyJmr3hWFfc/sYb762sOAmxdUkNboRhDxtMCK6jEKNJP'
    b'mK0SduKwLAAqbpFt/yw+qLUu/aF9oTh390dIGQhUgjlAoX+DkktswfngSdoGHE1SfOQ1koZssd5539wSSZj/ewhXJAhPGa2VUhPv'
    b'BwocoUgzKukOL7fdpadNfIgoBLqlWF5DMZqhYfx++5bsQgx7VHQMVOmt48wduEhfI4UoeA7fFB/z05RQj53w7RdgvMzV2LJ/6Ubt'
    b'umsrREt73B4Qm7eqLdwP3tdf7DGTd/u2txPeIKrtvq40i28rzzbBHzglpd/ANDfjZfWPWm3grCOtLkhfGV7dAPkMOamaeRrJEZAu'
    b'57ypUHi75lz3i6K1I04dCu69gsTSBINit3nRxvZf8Smo6SkE5Xdl1PpBu1TOv/0///si4DYxtoBkukIyDYRzkS1PnoLeNEOk7D1B'
    b'wH2HdMOONhwIiXcnBs4hoJ/vdwuvq4YHO5OG59E6e5I0cQBz33W09t3toNQMT4WIrGDVIDSL6Nu3dirOFsNsTef+/X4XoCEkaoeS'
    b'2Fyd9JkVV729GFYVh025DZSUzofBFkvAf1STw2I/Shw325YBkqTtDGj7hvsoOBLVYyWNPYVP7+Q1s+Wp+ZdZ3h9T+PYdNQ6MqNpC'
    b'ioqhkNPe9vc3BTW1MGKX3yFOuZ5ciKPw7wvTLrhG4MetODe4RPfrJB87exLQH9m3AkZ8T7uzRwid7DYJcLiU7kGfA347Gv1IeABM'
    b'qWZQy40aOOt7a7J/vnvpoIgWdzdbMbiRgNYv3tV/8ltov28BtkQluaZaysDPe7JLRNy5Mq72/hKpu/UMdSlgunEryDSATazNlnus'
    b'Znw7TQXvko3oYkavhGYOBlCMwH7/ARFIFIBUu79qaCrabY8zGgt+6PiQ7u22sIiOr4VOxjoqc3tBWpfLWMt+oOtNyhtfq//b9KkV'
    b'fUQW1N9QQC1VmkXex998G/jj9WZ6fwvFxjrWZJnvEWl5124jfPbbzRG8yUWYgUj9pP2SFjg+vSXPRFdKXjhKoPzd1sPRSyIuoDZu'
    b'ETr484JhAwPRfvGox37+eGXCFGIGWUds2+ePX6Pu6OuVeHheOWwFwCZUq5pieagXRQXn+xxWYO7GBiNDAJozzJfYl63dCJX9/i5I'
    b'Duz26xE0RyoV4nPaR3Ddwa6OiQS0G0Pn3j1SDb5+QT5v/8nvev6+a13wv/827+9PTAs+9g/6tUSBzmx/H6Cmzc2kpBzAiLIaRqro'
    b'IVwTry0yRjZ4Q/g2jMPF8J6WQLjFYTCTID4ZSIWlS79/vPCejUEemgbl/ll0TrE6/gbkHvlM/b9o1fHt+399pt7ftT1HrvZuuoBn'
    b'TIfbaubYRxUHbasf4F0cku42NmzAsBeDO2Hm6yOCL5ZgISam7YaCpoq4dE9wUcFlScJSPdlk38BUP9gk7y+rftbDREoS0HrzcaOo'
    b'kVvKF9fQNrFdCQs11j0mlYprfBub/Y23SVJYEq6UURKvPH/tEtchFOQkyLteWWLCJgHkOikdHKgOuuOqZvijUOPwlZcR4hL0OzK/'
    b'mIH/wIMu84sbXsLhtS07Sqwohqe00cggZWdwaJ2QZi93v9oUhpteoGBvqH73J0JRXufv9pewG3jHE4LLmfZomNgsQRRRG/7xCpQx'
    b'5rR3faaCr5vzlgRJ/nBr1r+kLvXcLanqFCS3MgKCiIOSCmx0B8OXw/c3p4xAsWyOXE6irAc+yt3WBqxR6zuErr0dZpm9DFMBHOea'
    b'CXO3uDfvJBC0ALgi+WL2KLrT3fLLrElhtLGHRzW9uwAjfX7EegiJ4Q70mG2AiEzyHPMY4JmA+lDCFX9s6/U11VgT7oAP+ybhuliS'
    b'zFwGYEkFVFKvML2CQyaLvsDscGqj7Q9icUcquEk0nC7ef20FmusykylBjubscQxVmX+0WBOvNJYt2M5ImiKPNvce1Jpg2zzrS6/n'
    b'WQUu09dKW/ML8rVa662at/pGSPRhhL2mz9opyhaSbD0xEG+tKsdM7+P+UqRZ8QQ+hu0d2eBucRzAneYxs5Fvkw1nDxcsFHbL8sME'
    b'74GHvs2MZeZAG0sGLfNJQiKG5VQ9WRBPNKCjhlm9il+EmqFqky09ZXuNE4jxBbvcCOtEtnDEFKnT/P2tm0eS9Hbc1CPeDZpdA4UM'
    b'dthb4Uj7erBW9KQX4p1WEA5BdTsJASZQ35DspfzNe/j7I03jaiXwfuUIvfrOn2u0WMUcLoVYgdHqwmomQzXV4rl+lxnWsNEx4Awj'
    b'nUlrLoA7TxA6SuKpZoXGDeusTN5kYKUW9KX6mhvGxbtWHEgRhb7ITiPdLW5fPni4N9+48BSPkEJaaGip3Rd76kymP5IchKnzU6/V'
    b'BavF5qognhp04KyX9wrgwcwgIlygFqlRPDiIm4V1F+ENJW4WueJlOEZl8qkhU99jdEseMMIYNZ8tcXdI7urN4aIpV1NS0j8QeFmu'
    b'fMUU9hz3TiX5QA2r1yhV9Mobdlb4cxDF6qd2Z2XB5K3hvIYq52R+MrGLyPYirVtK0OJ3EIL4qRoIBALJKM/UJAfnKahMx9JfcFCT'
    b'hL6YMkcOauxk47j7wbsMh6GNpxaaf+/Ch7JkgESreoqXl6ZFwkrcWEtoUXHsROBfso1txIHXoPGgo2Mgk6czkZ5snsPbtq9vqzVg'
    b'1fi8UtS190OTiXDmgkoMOt3A4jSpDqcNLIV3E9nLmDC2Z6QjYiukbyT+XaU5kVyGu5hBuTODKTYYnuEuGevl88I3QojPzykRf1NV'
    b'UPTwkgBQLJE+1zrDn+3HLzTdFdzeZjT8YjvFskieUmwNIdP6/lJ8laPiy286pggUbnzJlA4ZWzAkEaNHIuHl/jOUOCNquEpezHs0'
    b'arqMkxbi0V8UcIRgwhTS1xT871efL9Pxs5EmjUxVouP1sCFbLFSdPca5xCXCrkntD3Se9zDF0nhXbJJPHz5n31fwCPoiDsJUn0OJ'
    b'yVfuNiZNkx9qxjPDLHiHS3WET+WbHJPv3ilMxuFursDw3rLAp+ezKgDt2nDOODsEJib7R2HJE7KdH/Aeqz6c1yA/MLkka1fAPOa0'
    b'OsJemUDEFe6LSBbhm4X4XRYSVoezVL7+MWU7ckZo4ikgRFA+yimfiojZ+ztBjDQylRKDAX5m75GZ1OCcjkRGsI5f5i89OpGozHNQ'
    b'6Ecd+/mzX4fXf+iT/zsfdf7xUVUP/HzU8+991PvHR51K5vn6pbqrefW9zatfrl5/r497j5MFp0rSCZDfg4yHiX01pF7dB4/Eto2B'
    b'M1rxQ93zyJFhsu6L9Th87iVsf2YZ9fUlUbqUTdOtsEWE2eaID5LPibbg8wfxoputhm+PYPc/L7CAXvG4X2OzosZeKijuOEHCf3st'
    b'lLPjsaTCMSHFJbtzwdXCA7iYTqSTyLZpbt3JshuNiuLe7QeIy4JusD82wj/XTVu/AntcoT1FWqLTc0v3rfRmNMawrqOUowMtcZ4w'
    b'hHsHGO80gfqFX9oy0a6sA64s7i0OnkJu6RLeD2hBNBSZMj+1gIPwcygp+TpgwW+GY1HCaLUtsUxOcNZe2dFD2MIGiG/lbMddBcHG'
    b'JwPdY3HzpITDjXa7H5Asz12W2v4iL3bn2yKuBL3UirHMJuLKci5kBQ3n81jzZXoMLJU8XlGJ8Zh0+SwFhEQC8Mgjw0CfRc5kO27g'
    b'ZKg8Wwba/XxasXPlNGUq/S1xH2Li0UbeP2zcnA7P4fX9J7UlkxdComdyFz5XKJWSbxVpHzqSYtiEWVJmFCgZ9yqnC6fVaOd5G001'
    b'b3dZ2MJE1Tm5xIi8y+7Sez4xuyWLPE7nV7AVMrT8dP76kupjliEX55kRCkTdzu6U6wqr7i25lv4fooJvEhj9Pv6+ILXXQLTn3Cns'
    b'K4j1HOPOeGTlH7+dK6sndKGYBNSOu7vEYej2Agk+Ha+S6JOsORgxSmMnhYI3jGvWcUeRO0JoajAAKLLONt36FqJWZHLZPUi4ichk'
    b'1YLdXbKLWu05z8XlZpx50q7u+wXLBaY2dEL1/v0aoISOlEL860RmnXrIEbQ21tt0gO3VSVWi+BUG3HAgm50eTJ4we7knkmGYcCLo'
    b't1nFwhIDXR9DMW94ySgYNG4Ohfx8rbEqEiPjA6COvcBB3R23GfcrOMmLMaxqzPAr0jUwDCYjxHTcZuZwprsmWYoBLrDHvR+13SNa'
    b'ehXQvDGrFfUdYcZIo0RdAefzW97tZJP0lDjquDVg3pRgq3Am0DHN0uMIgJeLZZCrcMmJOwReYfntj/tSmtjZ5leqdu69rSFvuDig'
    b'CUWmajNNFasGJ4PKkW4r9WiYguLFYC7LgSFseu+A4eCYst5LphhUqW7GCg40bMtNFlT6ev2+sM3ecqxoCmQ3gMnwe3tWBFXwP+5/'
    b'dwESC1BmBEJMrCr6d5BhS0I3IhWQ5dsKq58csmp8y+dGl9/Q8Z9+Hb4bXfxi380muWGO3dImmim6uaizf71dE2Bl+QYmW2w8+FwF'
    b'u1mIxhold/TrS0hpnQAPo0MVNXxXQc03mgLs4NASHV+WxFTt+jGuhQEM5cFYm2a6jd8wwP/4sj5UKvtN38Ihaw+LYTYePtjEDNeL'
    b'V2t3UZJjTAJg3ugeIppIvIVKhFiPoqOTkUMaiLei6MrHnjFqBg0siMWD0/d71bdGEKjulnP66M2oxrD/Xr4xNnw8xzC+g/AlZILQ'
    b'+E5UoeA1irgdvqQxU15wBnZIYuGueByUIrdoc/rO+Dj8jRU6Fgzo3sWLWC0I0L8vUJ5jokUpWHz5/r6gUNxzSG78Stiq1tjS61KL'
    b'F+c6VwSX5KPuWJ1k8jCf9rpmS2A4Ij0dvi3GUWZ12P6SYdx2MbKx9N6tZgLvh+jFyHdYq0jhUDlNTLCvJdkVnznmJ7binQPeiarT'
    b'LAjRmndvwqcYOyMD61m0oujlfQctfkH+Lq34+qFyx5N59J3mmIAR3QnWtkC+PvgrHDlowXeuc0m3wu4h04XHxcarFqb29sZaR+Nb'
    b'+oxQPVdo/3FB334EgZWAvhqzNEyjsNoaKQp9X0G76IbpV9nfbTyjXTLBAVm22I49e5ZTvWfB2eM6pxHNAMmJNolSC0PC47VdwAKj'
    b'GeCH0qJzGV8136JCImiJuciJEqlof/7USF9ft/Hnn1OaDXqIa9NstgzUoJicn9gxuvzl32mfLKOt+MIV2kqM/5ubknJibSgte7Xw'
    b'1QEAQonn40vlLinLZ2cJTN6z/EIDosQFHQqg90aQ8m3qnZSMisPkvvtDC/6+dFoh+Pu8oqX2+aHMvf1zGoq9iYtDOTRCwbwJrKVl'
    b'LDXWC7EZG52tJU7UQ6NTNWL/5DrLNMhH3TR+S4r3G+fZ+/AD3fnIaurnBbXCr3LCkeHbPCcAariNxch5WDXITs0abetz8C6vkVX2'
    b'1jfDJTN14flnjPN+/J6IfwDT8/xWFsiUGZedBlY1b3xDVhDUcJKHrRe88AvieEqN5dJwNa/VRk0qe35eaDIR5nEqN7cM9mNieh2f'
    b'kkaHwWJL2UyXKN/RUO0PVVNiD4CCozvI9uGeZx1dIM5Hool1RZ9ro66IIFgvb7j7WJLC4zAz9S2B/UX7t3MDQYyoYIvM2B0ogcRt'
    b'8B2EWc5r4MxAnxVS9dncI0IlDvSmd+ec1iseaJc3VcCeJG8tmVH5Evl9QX7E+GOM85XX/HZ2a7+QXaQMd2M28RVAf4n7MyqjKc6M'
    b'j66pBHSgarAdNAPZAtgI4y2N7y/FZuZCNfNDRUWIIrQYd11j6Yt0zbIA5NlIyjdEyKihMQYovu8dMahfxYA1S/elxBsFU6+hd/19'
    b'QanLYKY3fcVReA4b1Mtu5sj5fq3otAmfZHbXAxeFjn/ndLf8LogIaNW3CNbVwpno+gnJuoLdStxAkJt4fsg2j2qbOSgMT48GlWsS'
    b'uFLOvVCeIlFIcGzRuWITsHyXWXDLV/cHgsp7crLZ1ESFN+fpax+aVyksvxo+3pQchaS+E+36/uMF4tFAeM6pPyg6tvPO5IDWVnAc'
    b'GTFAQUPLPNrW0RbXtMWpJBvXaOmZPjqYwBbUmHVc3bS35PBxt+k3Sw5BZLHPZXpspgyx4D5fsaA6NgC4k4anMtz4YjQ8jUzQS73t'
    b'PVIaLtrKY1CquLOIEscXd5aKYXucliX/HDb/muRZjLSz00fjepz0Iap2wywroTmcC4plo4i5jTGU/y1iMgr6Iq9mO4A6CL9VIUP+'
    b'GyS6pM33u9bN7M5YcIySThY+P/dBo3NE685V3FyWLXJm6qkGtX1pzgvffylfIJw0sIByHZ5cmEkPrE6WK4oEIOA1uLeWx3wyGPn3'
    b'a0t1gwmeHIuJo+rySmn/fi3FL0q70/7td5YzMEdypIBSdFpImKVQrdNyZjcwWF5uXQsJ0TZzyKybKz7SzG2B+vosZhKyW+xyV0+E'
    b'ZqQfOxUelkhEcriClfg1pSoLjbN52rBevkLsIcVoD9JFIX0OuA8b2e+vG/rD6dNNeVN00kzM756Fg6zBb72ithkKzx2Uio5A2Dk4'
    b'uGkCn0Yy91gyIznOubjK8eX2JM77fvp6/og4Zp9rydN2sKU9J1Ak/Kjqcff6I+sTLO4/ecZEBG9sBGItca+mMyMsFPaSeHFH2s0O'
    b'7OtnYAHgidRF4SX7/SVb3JRrYubKkyfkvE5IrSjSQTX1dfv9fvvj+1pqY4vU+b9U7n8dKjfTVudDDvbuEf5kQ0q4klRuWDnBmPr6'
    b'ph4nJ7YEkxs03aT+XWTiaDPuH9+lp8zvDsvI82PfGN9f/1aizPeKI6rz85MQFN6qOv+zCN+/f+Tvv6P/21v4Xzb332NzK8nFR7aN'
    b'GQMngNdc5KlUq7l47EGFrF9RQBE8IcPQEK7XOUQT8mf+67sG473fI8l4FKrA6OC1I4g15DljGvf/mWP++8I/h2T+DvD/KpJ5Hz+0'
    b'8X+Mc/63JHPK+XvUEc//RJL5OP/Iu/53OefvEf191/f3XWd1ByfgFSFOJL+KOPOFRA4eZvJhD/VqhXw3pEeOeDem9ZF+r/lqH+TD'
    b'NM+AUFT5ZZ68gvGCLaLcSxOg/v7++f0+16ZII29IwOyCaFwvbWg0MaPXKZTAAN8vQDVV3D1bXXJNGZzYvEVX5/trBJkNll9ff1Ob'
    b'1O2U/EVk1LGdDBoqam+MpI9v5yjXUMP5Xkq4hpR1dsXwVIVoXmN7qGLTtk9yAe0OlLkaW6PJsykMPtVKmbbDUhB3x7jJuMVjdVjO'
    b'0FEypKyqI1kNAFjO6j4Cxkv07Bo3D9fAd6KHAKsp7Iux72r/AvVK/N0BKWJYgSpDX0ZFWJT4BT44bRtzFdQv/+MFchR/XiACGi4D'
    b'FefN6TI2ts7w0/CIwFH4Kp/iom93fp2vWrGBJOc8tDk3R2YD1pHmDYpSStZcIYxryotVv4E12XcxYZUXKTUlK6r3bYTZGbYCYfC6'
    b'+d6SozJ+Udzxr/rjP/gux+/7+n3Tf/9dZgFSR/MCQHE3pjbFHgqI6NoxScwXUdgzjY+Ih7hWbohFN2kiHdh43TFxc7DB/c9eYiaJ'
    b'ovpscPQQDLPGaXZYvmUjZ0S7qRO1B5psM617m+Nfsu9cEOT+Ex788Y89+P/M53zt/2bPueeU0aBhl2de5JR5r7At1pbhsXkkNYn4'
    b'PILPp1O6RIuYpLpXf+Z/vlaqGcOWMtNGgrkJ28j6pz3h5Ht+PeH9H3jC//OenbH+5z87OZb8zzg0eS//4w7NMf6ph+Y/7Qk6/9En'
    b'qPwzzunvv7r2v8IJOM5/w6e4/9edgH38jzsBZ/k5897D8XUg/mMn4D+xpP15VPq/wqPS/zsWi1y6/6pHZf2Pe1T6f4Nicf22g+tf'
    b'oljs63+PmX/o2fmfWBsyUf8XrA3hmn89MPtfoTac/xIH3v+X2vDf/g8aOVDx'
)


def main():
    tree = ast.parse(Path(__file__).read_text(encoding="utf-8"))
    check(not any(isinstance(n, ast.Assert) for n in ast.walk(tree)),
          "optimization-dependent assert forbidden")
    check(not any(isinstance(n, ast.Constant)
                  and type(n.value) not in (int, bool, str, bytes, type(None))
                  for n in ast.walk(tree)),
          "inexact numeric literal forbidden")
    run_stage1_checks()
    run_stage2_checks()
    print("PASS ALL unified caps closure checks (0 ast.Assert, 0 floats, exact Q)")


if __name__ == "__main__":
    main()
