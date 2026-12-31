"""Index the specified monolith, check the anchors and reproduce the paper's examples.
Usage: python3 verify.py [/path/to/LanglandsMonolith.lean]
Uses Python's standard library. This does not run Lean.
"""
from pathlib import Path
from hashlib import sha256
from itertools import combinations, product
from fractions import Fraction as Q
from math import comb, prod
import re, sys, csv

here = Path(__file__).resolve().parent
src = Path(sys.argv[1]) if len(sys.argv)>1 else here / 'LanglandsMonolith.lean'
digest = sha256(src.read_bytes()).hexdigest()
assert digest == '9217facb98cc7004bf443a233f1c6f335b6f2975fc0caddf40d3416923f9f5d8'
lines = src.read_text().splitlines()
assert len(lines) == 198276
paper = (here.parent/'HeckeProfiles.typ').read_text()
assert digest in paper
mods,table = [],[]
pattern = re.compile(r"^(?:(?:private|noncomputable|protected) )?(theorem|def|abbrev|structure|lemma|inductive) ([^ :({\[]+)")
selected = [
(175151,175204),(160352,160363),
(9272,9272),(9554,9558),(22930,22936),
(22098,22116),(22160,22178),(22223,22248),(22423,22429),(22564,22568),
(14702,14716),(14957,14961),(18544,18546),(18625,18629),(18673,18680),(22930,22936),
(160364,160375),(160606,160611),
(9344,9346),(10066,10085),(10303,10308),(10407,10422),(10442,10490),(13848,13879),
(14164,14170),(14532,14532),(14567,14577),(14770,14770),(15001,15060),(15083,15140),
(18745,18752),(20356,20385),(22524,22528),(22698,22731),(22896,22904),
(78773,78783),(78927,78941),(79003,79012),(79162,79162),(79256,79266),(79303,79309),
(88689,88710),(88903,88912),(96029,96029),(132296,132329),(160438,160439),(160469,160469),
(160505,160605),(160770,160804),(161169,161195),(161471,161970),(162099,162110),
(166387,166456),(167049,167060),(167535,167562),(167732,167732),(167869,167869),
(167976,167976),(168382,168382),(171614,171620),(173715,173779),(175402,175416),
(175432,175545),(175557,175590),

(96,96),(39170,39180),(73946,73986),(100409,100457),(8516,8915),(8490,8505),(10084,10084),(10464,10464),(10601,10613),(10767,10798),
(14219,14420),(24156,24156),(24307,24325),(24478,24490),(75322,75446),(100280,100396),
(110383,110518),(110817,110828),(119056,119114),(123280,123322),(124462,124462),
(129201,129240),(130108,130183),(132204,132204),(132326,132328),(158245,158312),
(160267,160304),(160621,160767),(160824,160848),(160979,161168),(161471,161474),(161870,162101),
(164635,164701),(165361,165361),(165629,165645),(165715,166380),(166445,166452),
(167440,167440),(168461,169604),(173983,174132),(174219,174254),(174262,174535),(174645,174671),
(174821,174898),(174987,175134),(175210,175241),(175303,175344),(175527,175569),
(175902,176095),(176105,176128),(176225,176238),(193936,193946),(194174,194174),
(195161,195206),(196221,196227),(196545,198255)]
for i,l in enumerate(lines,1):
    if l.startswith('/- Source: '):
        mods.append([len(mods)+1,i,None,l[11:-3].strip()])
    if l.startswith('end RavelModule'):
        assert l==f'end RavelModule{mods[-1][0]}'
        mods[-1][2]=i
    m=pattern.match(l)
    if m and any(a<=i<=b for a,b in selected):
        table.append((i,*m.groups(),mods[-1][0],mods[-1][3]))
assert len(mods)==738 and all(r[2] for r in mods)
anchors={i:n for i,kind,n,_,_ in table}
for line in paper.splitlines():
    if line.startswith('  [') and '`' in line and re.search(r'\],\[\d{4,}',line):
        names=re.findall(r'`([A-Za-z0-9_]+)`',line)
        nums=re.findall(r'\d{4,}',line.split('],[')[-1])
        assert [anchors[int(i)] for i in nums]==names, (nums,names)
# Compare the source clauses, ignoring indentation. The comparator file is
# an external specification, kept apart from the Ravel source indexes.
conclusion = '\\n'.join(lines[197917:197935]).removesuffix(' := by')
predicate = '\\n'.join(lines[198075:198093])
assert conclusion.split()==predicate.split()
external = {'IsCuspForm':7814,'HasSatake':7847,'Eigenform':10130}
external_names=set(external)
if len(sys.argv)>2:
    spec=Path(sys.argv[2])
    assert sha256(spec.read_bytes()).hexdigest()=='7192667d9446d5714487fb3907e57df3184e74b949f0810ab0477fc7f0b54e1d'
    c=spec.read_text().splitlines()
    for name,line in external.items():
        assert c[line-1].startswith('structure '+name+' ')
    assert c[23720].startswith('structure AdicReciprocity ')
    print("External statement fingerprint and declaration anchors verified.")
for n in range(1,13):
    for j in range(1,n+1):
        assert j*(n-j)-j*(n-1)==-2*comb(j,2)
assert 5**2*Q(11,5**3)==Q(11,5)
print("Ravel predicate clauses and the Satake normalization checks passed.")
for name in set(re.findall(r'`([A-Za-z][A-Za-z0-9_.]*)`',paper)) - external_names - {'LanglandsMonolith.lean','Sections.tsv','Declarations.tsv','verify.py'}:
    assert any(a==name or a.split('.')[-1]==name.split('.')[-1] for a in anchors.values()),name
checks = [l.split()[-1] for l in lines[-12:] if l.startswith('#print axioms ')]
assert len(checks)==12 and all(n.split('.')[-1] in anchors.values() for n in checks)
for file, head, rows in [('Sections.tsv',['ordinal','start','end','section'],mods),
                          ('Declarations.tsv',['line','kind','name','ordinal','section'],table)]:
    with (here/file).open('w',encoding='utf8',newline='') as f:
        out=csv.writer(f,delimiter='\t',lineterminator='\n')
        out.writerow(head)
        out.writerows(rows)
reports = re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]", (here/'Axioms.txt').read_text())
assert [name for name,_ in reports]==checks
assert all(set(axioms.replace(' ','').replace('\n','').split(','))=={'propext','Classical.choice','Quot.sound'} for _,axioms in reports)
print(len(lines),'lines,',len(mods),'sections,',len(table),'selected declarations,',len(checks),'axiom queries')
for n in range(9):
    for j in range(n+1):
        cells=list(combinations(range(n),j))
        slots=[sum(s not in I for r in I for s in range(r+1,n)) for I in cells]
        assert all(x==sum(n-1-r for r in I)-comb(j,2) for x,I in zip(slots,cells))
        for q in (2,3,5):
            assert sum(q**x for x in slots)==prod(Q(q**(n-a)-1,q**(j-a)-1) for a in range(j))
        if (n,j)==(4,2):
            assert slots==[4,3,2,2,1,0] and sum(2**x for x in slots)==35
q,A,B=5,25,1225
F=2*(q+1)*A
s,D=q*q*F,q**3*F
u=B-A*A
v=F*(A-1-q*q)+(q+1)*u
w=(F,q*q*u,q*v-(q*q+1)*F)
b=Q(u,F)
m=A-1-q*q+(q+1)*b
matrix=((q*q,0,0),(q**3+q,-q-1,q),(A*(q**3+q),A*(q+1),A*q))
def mul(x): return tuple(sum(a*t for a,t in zip(row,x)) for row in matrix)
assert mul(w)==(s,(A-1-q*q)*s,(B-A*(1+q*q))*s)
assert tuple(Q(x,s) for x in w)==(Q(1,25),2,Q(29,25))
assert D==37500 and s==7500 and all(x%D==0 for x in mul((0,0,s)))
poly=(1,-b,m,-q*b,q*q)
assert sum(poly)==A and sum(poly)*sum((-1)**j*x for j,x in enumerate(poly))==B
assert [(-1)**j*Q(x,q**comb(j,2)) for j,x in enumerate(poly)]==[1,2,Q(11,5),Q(2,25),Q(1,625)]
assert w == (300,15000,8700)
assert m/q == Q(w[2],s)+1+Q(1,q*q)==Q(11,5)
for r in (Q(2),Q(-5,3),Q(1,7)):
    # gamma = r I_4 and D = (1/r) I_2. The finite factor is r^2.
    assert (1/r**2)**3 / (1/r**2)**2 * r**2 == 1

def symplectic_data(p,j):
    """Yield the rows of the second-edition representative table.
    The final triple is p^j times the symmetric matrix entries.
    """
    k=range(p)
    if j==1:
        yield (0,0,0,0,0,0)
        for z in k: yield (0,1,0,0,0,z)
        for x,y in product(k,repeat=2): yield (1,0,x,y,0,0)
        for x,y,z in product(k,repeat=3): yield (1,1,0,x,y,z)
        return
    yield (0,1,0,0,0,0)
    for x in k: yield (1,0,x,0,0,0)
    for y,t in product(k,range(p*p)): yield (1,2,0,0,p*y,t)
    for x,y,t in product(k,k,range(p*p)): yield (2,1,p*x,t,p*y,0)
    for z in range(1,p): yield (1,1,0,0,0,p*z)
    for x,y in product(range(1,p),k):
        yield (1,1,0,p*x,p*y,p*(y*y*pow(x,-1,p)%p))

def lattice(p,j,data):
    e1,e2,u,x,y,z=data
    a,b,nu=p**e1,p**e2,p**j
    # Columns of B(A,S,nu), multiplied by nu for exact division.
    scaled=((a*nu,0,0,0),(u*nu,b*nu,0,0),
            (a*x+u*y,b*y,nu**2//a,-u*nu**2//(a*b)),
            (a*y+u*z,b*z,0,nu**2//b))
    assert all(t%nu==0 for col in scaled for t in col)
    cols=[tuple(t//nu for t in col) for col in scaled]
    for r,S in enumerate(cols):
        for a,T in enumerate(cols):
            assert sum(S[i+2]*T[i]-S[i]*T[i+2] for i in range(2)) == nu*((r==a+2)-(a==r+2))
    # Generate the lattice modulo nu by adjoining one cyclic subgroup at a time.
    U={(0,0,0,0)}
    for col in cols:
        if tuple(t%nu for t in col) in U: continue
        old=U.copy()
        for m0 in range(1,nu):
            c=tuple(t*m0%nu for t in col)
            if c in old: break
            U.update(tuple((v[t]+c[t])%nu for t in range(4)) for v in old)
    assert len(U)==nu**2
    assert len({tuple(x%p for x in v) for v in U})==p**(3-j)
    return frozenset(U)

for p in (2,3,5):
    for j in (1,2):
        rows=list(symplectic_data(p,j))
        assert len(rows)==(p+1)*(p*p+1)*p**(j-1)
        assert len(set(lattice(p,j,r) for r in rows))==len(rows)
        if j==2:
            assert sum(r[:2]==(1,1) for r in rows)==p*p-1
        print(f'q={p} operator {j} has {len(rows)} distinct lattice classes')
print('All anchors, slot counts, residue, quartic, frame and symplectic examples passed.')

# Section 9.11. At the identity the radial shifts replace selected
# rows by companion rows. Test every size and several coefficient sets.
from itertools import permutations
def det4(matrix):
    return sum((-1)**sum(p[i]>p[j] for i,j in combinations(range(4),2))
               * prod(matrix[i][p[i]] for i in range(4)) for p in permutations(range(4)))
for b0,m0,d3,d4 in [(2,11,10,25),(-3,7,-15,25),(0,0,0,1),(Q(7,3),Q(-3,2),8,9)]:
    companion=((0,1,0,0),(0,0,1,0),(0,0,0,1),(-d4,d3,-m0,b0))
    ident=tuple(tuple(int(i==j) for j in range(4)) for i in range(4))
    for j,coeff in enumerate([1,b0,m0,d3,d4]):
        terms=[det4([companion[h] if h in sel else ident[h] for h in range(4)])
               for sel in combinations(range(4),j)]
        assert sum(terms)==coeff
        assert sum(x!=0 for x in terms)<=1
def pair(row,x):
    return sum(a*b for a,b in zip(row,x))
mark,trace,middle,alt=(1,1),(1,-1),(2,-2),(0,1)
both,second=(Q(1,2),Q(1,2)),(1,0)
assert [pair(r,both) for r in (mark,trace,middle)]==[1,0,0]
assert pair(mark,second)==1 and pair(alt,second)==0
assert trace[0]*alt[1]-trace[1]*alt[0]!=0
print('Section 9.11 radial determinants and common-mark example passed.')
