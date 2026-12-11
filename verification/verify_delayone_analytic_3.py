"""Small exact word and algebra checks. Run from the report directory."""
import gzip
import json
import os
import runpy
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations


def need(ok, message):
    if not ok:
        raise ArithmeticError(message)


def word_model(pred):
    full = sum(pred)
    def available(s):
        return [a for a, p in pred.items() if not s & a and not p & ~s]
    @lru_cache(None)
    def count(s):
        return 1 if s == full else sum(count(s|a) for a in available(s))
    def words(s=0):
        if s == full:
            yield ()
        for a in available(s):
            for tail in words(s|a):
                yield (a,) + tail
    return count, words


def audit_ambient(mod, target):
    core = mod['Ambient'](target)
    bit = core.bits
    pred = dict(core.prereq)
    b, w, A, B, C = (bit[k] for k in ('b','w1','u1','u2','u3'))
    unseen = 1 << len(pred)
    ideal = target.startswith('ideal')
    if target == 'ideal':
        # A B-private ideal letter and a shared gate above w and A.
        pred[unseen] = B
        pred[2*unseen] = w|A|B
    elif ideal:
        pred[unseen] = bit['z']|bit['y']|B|C
    else:
        # An exterior tail gives nonzero mass to w1,w2 before b.
        pred[unseen] = bit['w2']
        pred[2*unseen] = B|C|b|w|bit['w2']
    count, words = word_model(pred)
    total = count(0)
    pt = [F(count(s), total) for s in core.ideals]
    limits = {(s,a): (F(count(s|a),count(s)),)*2 for s,a in core.edges}
    need(core.tighten(limits) is not None, 'real ambient rates')
    for s in core.complete:
        need(count(s) == sum(count(s|a) for a in core.avail[s]), 'spurious completeness')
    for row in mod['deletion_planes'](core,limits):
        need(mod['value'](row,pt)<=0, 'ambient deletion plane')
    pairs = core.fixed+core.pairs+[(b,a) for a,b in core.pairs]
    if target.startswith('b1'):
        pairs.append((B|C, bit['w2']))
    wins = Counter()
    joint_tail = front = extra = long_excess = 0
    for word in words():
        pos = {a:i for i,a in enumerate(word)}
        for left, right in pairs:
            earliest = next(v for v in word if v & (left|right))
            wins[left,right] += bool(earliest & left)
        if ideal:
            before = word[:pos[w]]
            is_extra = any(v not in (b,A,B,C) for v in before)
            extra += is_extra
            residual = [v for v in word if v not in (b,w)]
            long_excess += is_extra and set(residual[:3]) == {A,B,C}
        else:
            t, x = bit['w2'], bit['x']
            if pos[t] < min(pos[B],pos[C]):
                if pos[x] < pos[t]:
                    joint_tail += 1
                else:
                    front += 1
    for choices in (core.pairs, [(v,u) for u,v in core.pairs]):
        def audit(a, d, row):
            need(total*mod['value'](row,pt) <= wins[a,d], 'invalid ambient race')
        core.rows(limits, choices, audit)
    bw = b|w
    if ideal:
        def q(mask):
            return count(bw|mask)
        base_z = 3*q(0)+2*sum(q(i|j) for i,j in combinations((A,B,C),2))+6*q(A|B|C)
        need(total-base_z == extra and extra > 0, 'positive ideal excess count')
        need(6*(count(b|A|B|C)-q(A|B|C))==long_excess, 'three-head excess count')
        # The head-only slack transfer is an implication of a strict root comparison.
        # Test its unconditional counting identity on actual extra lifts instead.
        p = F(q(A),q(0))
        base_n = q(A)+2*(q(A|B)+q(A|C))+6*q(A|B|C)
        actual_n = sum(word.index(A)<word.index(w) for word in words())
        need(3*(actual_n-base_n)-extra >= (6*p-1)*extra/(1+3*p), 'prefix insertion gain')
    else:
        t, x = bit['w2'], bit['x']
        g1, g2 = count(bw|t|A), count(bw|t|A|x)
        need(front == total-count(b)-count(bw)+2*count(bw|t)+3*g1, 'exterior front')
        beta = F(g2,g1)
        factor = 3/(1-beta) if target == 'b1-gated' else (4-3*beta)/(1-beta)**2
        need(joint_tail > 0 and joint_tail <= factor*g2, 'exterior tail series')
    print(target, 'full P words', total, 'race and insertion counts PASS')


def audit_head(mod):
    core = mod['Core'](3,1,False,'any')
    bit, pred = core.bits, dict(core.prereq)
    A, B, C, z, v, x = (bit[k] for k in ('u1','u2','u3','z1','z2','x2'))
    # C can start a run in either lift. Both a B-private letter and a shared gate exist.
    y = 1 << len(pred)
    pred[y] = B
    pred[2*y] = B|v
    count, words = word_model(pred)
    total = count(0)
    limits = {(s,a): (F(count(s|a),count(s)),)*2 for s,a in core.edges}
    pt = [F(count(s),total) for s in core.ideals]
    need(core.tighten(limits) is not None, 'real residual rates')
    for row in mod['deletion_planes'](core,limits):
        need(mod['value'](row,pt)<=0, 'residual deletion plane')
    wins, fiber = Counter(), Counter()
    allmass = 0
    for word in words():
        d = next(i for i,h in enumerate(word) if h not in (A,B,C))
        weight = d+2
        allmass += weight
        fiber[tuple(a for a in word if a not in (A,B))] += weight
        for a,b in combinations(word,2):
            wins[a,b] += weight
    # Independently place both heads into every admissible pair of gaps in T.
    for tau, observed in fiber.items():
        def slots(h):
            closure = h
            for a,parents in pred.items():
                if closure & parents:
                    closure |= a
            return next((i for i,a in enumerate(tau) if a & closure),len(tau))
        weight = 0
        for i in range(slots(A)+1):
            for j in range(slots(B)+1):
                orders = ((A,B),(B,A)) if i == j else ((A,B),)
                for order in orders:
                    gaps = [[] for _ in range(len(tau)+1)]
                    for a in order:
                        gaps[i if a == A else j].append(a)
                    word = [a for k,gap in enumerate(gaps) for a in gap+list(tau[k:k+1])]
                    d = next(k for k,h in enumerate(word) if h not in (A,B,C))
                    weight += d+2
        need(weight == observed, 'two-deletion fiber weight')
    need(total*mod['value'](core.Z,pt) == allmass, 'residual normalizer')
    def audit(a,b,row):
        need(total*mod['value'](row,pt) <= wins[a,b], 'invalid residual orientation bound')
    for choices in (core.pairs, [(b,a) for a,b in core.pairs]):
        core.rows(limits, choices, audit)
    for name in ('survivor0','survivor1'):
        _, choices = mod['make'](['head',3,1,False,'any'],name)
        need(len(choices)==7, 'missing focus orientation')
    print('head', total, 'R words;', len(fiber), 'two-head deletion fibers PASS')


def audit_models():
    _here = os.path.dirname(os.path.abspath(__file__))
    mod = runpy.run_path(os.path.join(_here, 'verify_delayone_boxes_ext.py'))
    audit_head(mod)
    for profile in mod['AMBIENT']:
        audit_ambient(mod, profile)
    # A feasible dictionary and a genuine ray; an invalid proof and an incomplete
    # partition must be rejected even under the optimized interpreter.
    base = mod['base']
    rows = [{0: F(-1),-1:F(1)}, {0:F(1)}]
    _, ray = base['phase_one'](rows,1)
    base['check_ray'](rows,ray)
    pt, _ = base['phase_one']([rows[0]],1)
    need(pt is not None and pt[0] >= 1, 'feasible dictionary')
    for fn,args in [(base['check_ray'],(rows,{})),
                    (mod['replay'],(dict(format=mod['FORMAT'],profile=['ideal'],focus='all',
                                          leaves=1,tree=dict(kind='order',children=[])),))]:
        try:
            fn(*args)
        except ValueError:
            continue
        raise ArithmeticError('invalid proof accepted')
    print('Farkas and partition negative controls PASS')


def two_head_algebra():
    # Test the coefficient identities on a basis in d,p,t,f,g_before,g_after,h.
    for k in range(7):
        d,p,t,f,gb,ga,h = [F(j==k) for j in range(7)]
        g = gb+ga
        Z = 3*(d+p)+2*t+f+g+h
        S21 = Z-3*(3*p+t+g+h/2)
        S1w = Z-3*(d+2*t+f+ga+h)
        need(S21+2*S1w == 3*(d-3*t-f-2*ga-3*h/2), 'head slack combination')
        if f == 0:
            need(5*d-Z == (2*S21+S1w)/3+ga, 'two-head normalization bound')
    r = F(9,25)
    need(54*r**3+34*r**2-7*r-5 < 0, 'marked first cutoff')
    need(F(4,3)*(1-F(1,6)**2) == F(35,27) > (1+1/r)/3, 'mixed membership')
    need(F(3,16)*F(35,3)>1 and F(1,4)*11-1>1, 'two-head run slopes')
    W = F(25,108)
    def cubic(x):
        return (F(2,3)-x)*(1+(F(4,3)+x)*x-(5-9*x)/35)
    need([cubic(u)-F(5,9) for u in (F(0),W)] == [F(1,63),F(1259,1259712)],
         'two-head race endpoints')
    print('arbitrary two-head k=2 endpoint gaps',F(1,63),F(1259,1259712))


def audit_two_head_ideals():
    A,B,z1,z2,y,gate,b,w = (1 << i for i in range(8))
    pred = {A:0,B:0,z1:A,z2:A,y:B,gate:A|B}
    count, words = word_model(pred)
    mass = count(0)
    d,p,t = count(A),count(B),count(A|B)
    for private in (0,z1,z2,z1|z2):
        ideal = A|B|y|gate|private
        ambient = {v:parents|b|(0 if v & ideal else w) for v,parents in pred.items()}
        ambient.update({b:0,w:0})
        _, full_words = word_model(ambient)
        z = inv = marked = 0
        for word in full_words():
            z += 1
            inv += word.index(B) < word.index(A)
            marked += word.index(A) < word.index(w)
        f = gb = ga = h = 0
        for word in words():
            length = next((i for i,v in enumerate(word) if not v & ideal),len(word))
            both = word[1] in (A,B)
            for j in range(2+int(both),length+1):
                if both:
                    h += 1
                elif word[0] == A:
                    f += 1
                elif A in word[:j]:
                    ga += 1
                else:
                    gb += 1
        need(z == 3*mass+2*t+f+gb+ga+h, 'two-head full count')
        need(z-3*inv == 3*d-6*p-t+f-2*(gb+ga)-F(h,2), 'actual inversion slack')
        need(z-3*marked == 3*p-4*t-2*f+gb-2*ga-2*h, 'actual marked slack')
        need(gb>0 and f+ga+h >= 3*F(d,mass)*gb, 'actual extra slot injection')
        need((f==0) == (private==0), 'first private membership')
    print('four two-head ideal memberships and direct full-word slacks PASS')


def old_margin():
    _here = os.path.dirname(os.path.abspath(__file__))
    old = runpy.run_path(os.path.join(_here, 'verify_delayone_m3_k1.py'))
    with gzip.open(os.path.join(_here, 'certs_delayone', 'cert_m3_k1.json.gz'), 'rt', encoding='utf-8') as stream:
        data = json.load(stream)
    radii = []
    unconditional = []
    short_radii = []
    for first,second in (('before','before'),('before','after'),('after','before'),('after','after')):
        stack = [(data['branches'][first+'_'+second],[F(0)]*7,[F(1)]*7)]
        nb, auto, risks, short = 0, 0, [], []
        while stack:
            node, lo, hi = stack.pop()
            if not node['leaf']:
                i,mid = node['split'],F(*node['mid'])
                need(type(i) is int and 0<=i<7 and lo[i]<mid<hi[i], 'old partition')
                l2,h2 = lo.copy(),hi.copy()
                l2[i]=h2[i]=mid
                stack.extend([(node['left'],lo,h2),(node['right'],l2,hi)])
                continue
            cert = node['cert']
            bound = old['verify_leaf'](lo,hi,first,second,cert)
            pl, ph = old['q_iv'](old['P_Q'][0],lo,hi)
            floors = [max(F(5,11),pl)] + [max(F(0),old['q_iv'](row,lo,hi)[0])
                                            for row in old['P_Q'][1:]]
            gains = [(6*p-1)/(1+3*p) for p in floors]
            gain = gains[0]
            # Costs for the old verifier's >= rows, including the signed u1:w cost.
            # Row 4 uses the original head-class linear combination.
            def cost(i):
                if i == 0 or 14 <= i < 38:
                    return F(0)
                if 1 <= i <= 3:
                    return -2*gains[i-1]
                if i == 4:
                    return 16-18*gain
                if i >= 38:
                    later = 1 if i < 40 else 2
                    branch = first if later == 1 else second
                    return -gains[later] if branch == 'after' else F(1)
                return F(2)
            loss = sum(F(n,d)*cost(i) for i,n,d in cert['y'])
            # Use independent upper bounds on Delta in this leaf.
            mean_lo,_ = old['q_iv']((1,1,1,2,2,2,3),lo,hi)
            _,slack2 = old['q_iv']((0,6,6,-1,-1,8,-2),lo,hi)
            top = min(F(283,117)-mean_lo,slack2/(2*gain))
            if ((first,second) == ('after','before') or ph <= F(5,11) or pl >= F(4,5)
                    or loss <= 0 or bound+loss*top <= 0):
                auto += 1
            else:
                risks.append(-bound/loss)
            if (first,second) != ('after','before') and ph > F(5,11) and pl < F(4,5):
                def costs_by_run(i):
                    if i == 0 or 14 <= i < 38:
                        return 0,0
                    if i <= 3:
                        return -4,2
                    if i == 4:
                        return -44,34
                    if i < 38:
                        return -1,2
                    direction = first if i < 40 else second
                    return (-2 if direction == 'after' else 1),1
                long_loss,short_loss = [
                    sum(F(n,d)*costs_by_run(i)[j] for i,n,d in cert['y']) for j in (0,1)]
                if long_loss <= 0:
                    caps = [(F(0),F(0))]
                    long_loss = F(0)
                else:
                    caps = [(F(6792,12427),F(4811,12427)),(slack2/4,F(1,2)),
                            (F(283,117)-mean_lo,F(0)),(F(283,117)*hi[6],F(0))]
                thresholds = []
                for offset,slope in caps:
                    constant = bound+long_loss*offset
                    coefficient = short_loss+long_loss*slope
                    if constant < 0:
                        if coefficient == 0:
                            break
                        thresholds.append(-constant/coefficient)
                else:
                    need(thresholds, 'uncovered pure three-head excess leaf')
                    short.append(max(thresholds))
            nb += 1
        need(nb > 0, 'empty old tree')
        radii.append(min(risks) if risks else None)
        unconditional.append((auto,nb))
        short_radii.append(min(short) if short else None)
    need(sum(n for _,n in unconditional)==146 and old['negative_test'](data),'old leaf audit')
    need(radii == [F(179857,9831168),F(3955,170496),None,F(18601,2131200)]
         and unconditional == [(8,35),(8,34),(9,9),(52,68)], 'excess-run certificate ledger')
    need(short_radii == [F(179857,16293888),F(3955,170496),None,F(857,2172192)],
         'short head-run certificate ledger')
    print('old-tree unrestricted leaves excluded',unconditional)
    print('old-tree excess radii',*(str(x) for x in radii))
    print('old-tree extra mass on shorter head runs',*(str(x) for x in short_radii))
    return radii,unconditional


def short_checks():
    # Deliberately certify a box around the four-decimal diagnostic without
    # treating any decimal display as an exact probability.
    def lo(n):
        return F(10*n-5,100000)
    def hi(n):
        return F(10*n+5,100000)
    lower = (3*lo(1727)+(11*lo(2923)-3*hi(2018))*lo(499)/hi(2018)
             +3*lo(529)*lo(1727)/hi(6548))
    top = (3+2*sum(hi(n) for n in (2018,347,153))+6*hi(100))/3
    need(lower-top > F(1,100),'diagnostic insertion gap')
    need(hi(499)/lo(2018)<lo(1727)/hi(6548),'diagnostic retained-minimum defect')
    need(4*lo(1727)>hi(6548) and 24*hi(6548)+17*(hi(2018)+hi(347))+8*hi(153)<21,
         'diagnostic inside the excluded region')
    for k in range(5):
        one,p,s,t,c = [int(j==k) for j in range(5)]
        coeff = 11*one-8*p-3*s+8*c
        norm = 3*one+2*(s+t)+6*c
        need(3*coeff-4*norm == 21*one-24*p-17*s-8*t,'regional elimination identity')
    print('diagnostic box lower bound minus Z/3', lower-top)
    n=707
    for a in (F(1,2),F(13,25)):
        c=F(18,25)-a
        need(c*(3*a+2*F(7,25)*c)>=F(209,625),'three-maxima endpoint')
    need(F(42,125)>=F(1,3)+F(1,2*(n-2)) and
         F(209,625)>=F(1,3)+F(3,4*(n-3)), 'reverse prefix losses')
    need(81*F(13,25)**3-45*F(13,25)**2+1>0,'old polynomial comparison')
    print('three reverse minima through 13/25 at size',n)
    u = F(1,30000)
    need(3*F(2,7)+2*F(2,7)**2>1 and 3*F(2,7)*(1+F(2,7))>1,
         'tilt coefficients for missing head')
    need(F(1,5)-u>F(19,100) and F(11,5)+F(100,19)<8 and 26*u<F(1,1000),
         'conditioning costs')
    need(F(9,2)/(1-8*u)<5 and F(1,5)-9*u>F(19,100) and F(6,11)+8*u<F(11,20),
         'conditioned head masses')
    need(F(2,5)*(F(19,100)-F(15,1000))/5>F(1,80) and F(3,400)>F(3,1000),
         'stable lower orientation')
    for p in (F(19,100),F(11,20)):
        need(23*p-17*p*p-3>F(3,4), 'stable upper orientation')
    need(3*108**2>187**2 and 3*152**2>263**2,'B1 ratio thresholds')
    need((2-F(5,14))/(1-F(5,14))**2==F(322,81)
         and (2+F(25,63))/(1-F(25,63))==F(151,38),'B1 series coefficients')
    need(1+F(4,5)+F(4,5)**2/2>F(40,19)
         and (F(4,5)+F(1,20))*F(2,17)==F(1,10) and F(17,40)>F(14,33),
         'adaptive three-minimum test')


if __name__ == '__main__':
    two_head_algebra()
    audit_two_head_ideals()
    short_checks()
    old_margin()
    audit_models()
    print('PASS')
