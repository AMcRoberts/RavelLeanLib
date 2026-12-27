# Ravel Project, various models
# References and scope in docs/AbelianSurfaces.md.
"""Exact arithmetic front end. PARI computes curves and newforms.
Lean's native engine multiplies local factors. No string expressions are accepted."""
import json,sys,os,subprocess,shutil,math
from pathlib import Path
from fractions import Fraction
from itertools import product
BASE=Path(__file__).resolve().parent
ROOT=BASE.parents[1]
def integer(n):
    if type(n) is not int:raise ValueError('expected integer')
    return n
def vec(v,size=None):
    if not isinstance(v,(list,tuple)) or (size!=None and len(v)!=size):raise ValueError('wrong vector shape')
    return [integer(x) for x in v]
def gp(method,*args):
    if method not in ('ravelForm','ravelRecover','ravelEll','ravelCurve','ravelNew','ravelWedge'):raise ValueError('unknown operation')
    param=[vec(a) if isinstance(a,(list,tuple)) else integer(a) for a in args]
    pref=Path(os.environ.get('PARI_PREFIX',ROOT/'.lake/build/face-oracle/pari/usr'))
    exe=pref/'bin/gp'
    env=dict(os.environ)
    if exe.is_file():
        dirs=[str(a.parent) for a in (pref/'lib').glob('**/libpari*.so*')]
        env['LD_LIBRARY_PATH']=':'.join(dirs+[env.get('LD_LIBRARY_PATH','')])
    else:exe=shutil.which('gp')
    if not exe:raise RuntimeError('install PARI/GP or set PARI_PREFIX')
    call=method+'('+','.join(map(str,param))+')'
    src=(BASE/'Surfaces.gp').read_text()+'\nprint('+call+')\n'
    p=subprocess.run([str(exe),'-q','-f','-s','96M'],input=src,text=True,capture_output=True,env=env)
    if p.returncode or not p.stdout.strip() or '***' in p.stderr:raise ValueError(p.stderr.strip() or 'GP failed')
    return json.loads(p.stdout)
def primes(B):
    return [i for i in range(2,B+1) if all(i%k for k in range(2,math.isqrt(i)+1))]
def expand(factors,B):
    src=dict(bound=B,factors=sorted([p,vec(c,4)] for p,c in factors.items()))
    p=subprocess.run([str(ROOT/'.lake/build/bin/surface-coeff')],input=json.dumps(src)+'\n',text=True,capture_output=True)
    if p.returncode:raise ValueError(p.stderr.strip())
    return json.loads(p.stdout)
def recover(level,coeffs,height):
    if integer(level)<1 or integer(height)<0:raise ValueError('positive level and nonnegative search height required')
    row=gp('ravelRecover',level,vec(coeffs),height)
    if not row:return dict(status='search_exhausted',level=level,height=height)
    v,b,q,h=row
    return dict(status='matched',level=level,model=v,sturm=b,coefficients=q,height=h)
def elliptic(v,B,verify=False):
    model,N,q,b,test,bad=gp('ravelEll',vec(v,5),B,int(verify))
    factors={p:[-q[p-1],0 if N%p==0 else p,0,0] for p in primes(B)}
    if expand(factors,B)!=q:raise ArithmeticError('elliptic coefficients disagree')
    return dict(model=model,level=N,coefficients=q,sturm=b,newform=test,bad=bad,factors=factors)
def multiply(l,r):
    a,b=l[:2];c,d=r[:2]
    return [a+c,b+a*c+d,a*d+b*c,b*d]
def split(left,right,B,verify=False):
    e=elliptic(left,B,verify);f=elliptic(right,B,verify)
    factors={p:multiply(e['factors'][p],f['factors'][p]) for p in primes(B)}
    q=expand(factors,B)
    check=[sum(e['coefficients'][k-1]*f['coefficients'][n//k-1] for k in range(1,n+1) if n%k==0) for n in range(1,B+1)]
    if q!=check:raise ArithmeticError('Dirichlet convolution disagrees')
    return dict(source='elliptic product',left=e,right=f,conductor=e['level']*f['level'],factors=factors,coefficients=q)
def generic_end_test(factors):
    """For good genus-two factors only. Two primitive nonnormal quartic
    Frobenius fields with distinct quadratic subfields. See docs."""
    from math import isqrt
    candidates=[]
    for p,(a,b,c,d) in factors.items():
        if p==2 or a%p==0 or c!=p*a or d!=p*p:continue
        D=a*a-4*(b-2*p)
        M=(b+2*p)**2-4*p*a*a
        if min(D,M)<=0 or any(isqrt(t)**2==t for t in [D,M,D*M]):continue
        new=dict(p=p,polynomial=[1,a,b,c,d],D=D,M=M)
        for prev in candidates:
            v=D*prev['D']
            if isqrt(v)**2!=v:return [prev,new]
        candidates.append(new)
    return []

def curve(v,B,h=(0,)):
    K,F,unknown,red=gp('ravelCurve',vec(v),vec(h),B)
    factors=dict(F)
    for p,(a,b,c,d) in F:
        if c!=p*a or d!=p*p:raise ArithmeticError('invalid reciprocal polynomial')
    return dict(source='genus two',P=v,Q=h,branch_discriminant=K,conductor_exponents=red,
                two_prime_witness=generic_end_test(factors),factors=factors,unknown=unknown,coefficients=expand(factors,B))
def even(a,b,c,B,verify=False):
    if c==0:raise ValueError('singular at zero')
    v=[c,0,b,0,a,0,1]
    doc=curve(v,B)
    d=split([0,a,0,b,c],[0,b,0,a*c,c*c],B,verify)
    for p,F in doc['factors'].items():
        if F!=d['factors'][p]:raise ArithmeticError('split mismatch')
    d.update(source='even sextic',curve=doc);return d
def reverse_product(levels,coefficients,height):
    N,M=vec(levels,2);v=vec(coefficients);B=len(v)
    if min(N,M,B)<1:raise ValueError('missing form data')
    left=gp('ravelForm',N,B);right=gp('ravelForm',M,B)
    found=[]
    for i,f in enumerate(left):
        for j,g in enumerate(right):
            if N==M and j<i:continue
            if all(sum(f[k-1]*g[n//k-1] for k in range(1,n+1) if n%k==0)==v[n-1] for n in range(1,B+1)):
                found.append([recover(N,f,height),recover(M,g,height)])
    return dict(levels=levels,candidates=found,precision=B)
def genus_model(relation,B,factors):
    if not relation:return dict(status='no_unique_sextic_relation')
    den,num=relation
    v=[integer(x)*den for x in num]
    import sympy as S
    t=S.Symbol('t')
    g=S.Poly.from_list(v[::-1],t)
    if g.degree() not in (5,6) or not g.discriminant():
        return dict(status='singular_or_lower_genus',relation=relation)
    geom=curve(v,B)
    for p,c in geom['factors'].items():
        if c!=factors[p]:raise ArithmeticError(f'Frobenius mismatch at {p}')
    return dict(status='reconstructed',relation=relation,y_scale=den,geometry=geom)

def modular_sources(N,B):
    if integer(N)<1:raise ValueError('positive level required')
    rows=gp('ravelNew',N,B)
    out=[]
    for K,d,sturm,f,g,relation in rows:
        V=dict(level=N,degree=d,field=K,sturm12=sturm,basis=[f,g] if d==2 else [f])
        if d==2:
            factors={}
            # Norm of 1 - a_p T + p T² (degree one or zero at bad primes).
            for p in primes(B):
                trace=2*f[p]-K[1]*g[p]
                norm=f[p]**2-K[1]*f[p]*g[p]+K[0]*g[p]**2
                q=p if N%p else 0
                factors[p]=[-trace,norm+2*q,-q*trace,q*q]
            V.update(factors=factors,coefficients=expand(factors,B),conductor=N*N,
                     model=genus_model(relation,B,factors))
        else:
            factors={p:[-f[p],p if N%p else 0,0,0] for p in primes(B)}
            if expand(factors,B)!=f[1:B+1]:raise ArithmeticError('rational form recurrence')
            V.update(factors=factors,coefficients=f[1:B+1],conductor=N)
        out.append(V)
    return out

def modular_curve(N,indices,B):
    idx=vec(indices)
    if len(idx) not in [1,2]:raise ValueError('select one degree-two orbit or two distinct rational forms')
    rows=modular_sources(N,B)
    if min(idx)<0 or max(idx)>=len(rows):raise ValueError('orbit index out of range')
    if len(idx)==1:
        if rows[idx[0]]['degree']!=2:raise ValueError('a single rational orbit has dimension one')
        return rows[idx[0]]
    a,b=[rows[i] for i in idx]
    if idx[0]==idx[1] or a['degree']!=1 or b['degree']!=1:raise ValueError('expected two different rational orbits')
    f,g=a['basis'][0],b['basis'][0]
    st=a['sturm12'];relation=gp('ravelWedge',f,g,st)
    factors={p:multiply(a['factors'][p],b['factors'][p]) for p in primes(B)}
    return dict(level=N,orbits=idx,sturm12=st,basis=[f,g],conductor=N*N,factors=factors,
                coefficients=expand(factors,B),model=genus_model(relation,B,factors))

def local_wd(F,N,inertia):
    # Matrices of an actual WD representation are inputs. Compute the
    # local factor on ker N intersected with all inertia-fixed spaces.
    import sympy as S
    def mat(a):return S.Matrix([[S.Rational(str(x)) for x in row] for row in a])
    A=mat(F);n=A.rows;Z=mat(N);I=S.eye(n)
    if n!=A.cols or n<1 or n>4 or Z.shape!=A.shape or not A.det() or Z**n!=S.zeros(n):
        raise ValueError('require invertible Frobenius and nilpotent monodromy in dimension 1..4')
    K=Z
    for M in inertia:
        m=mat(M)
        if m.shape!=A.shape or not m.det() or m*Z!=Z*m:raise ValueError('invalid inertia generator')
        K=K.col_join(m-I)
    basis=K.nullspace();r=len(basis)
    if not r:return dict(dimension=0,poly=[1],basis=[],action=[])
    W=S.Matrix.hstack(*basis)
    if K*A*W!=S.zeros(K.rows,r):raise ValueError('Frobenius does not preserve the invariant kernel')
    U=W.gauss_jordan_solve(A*W)[0]
    def encode(T):return [list(map(str,row)) for row in T.tolist()]
    return dict(dimension=r,poly=list(map(str,U.charpoly().all_coeffs())),basis=encode(W),action=encode(U))

def ratio_model(poly,num,den,B):
    # Take the minimal polynomial of a rational function on an algebraic field.
    import sympy as S
    x,z=S.symbols('x z')
    def val(v):return sum(a*x**j for j,a in enumerate(vec(v)))
    g=S.Poly(val(poly),x,domain=S.QQ)
    if not g.is_irreducible:raise ValueError('field polynomial must be irreducible')
    A=val(num);D=val(den)
    if S.rem(D,g.as_expr(),x)==0:raise ValueError('zero denominator in field')
    R=S.Poly(S.resultant(g.as_expr(),D*z-A,x),z,domain=S.QQ).sqf_part().monic()
    scale,prim=R.clear_denoms(convert=True)
    coeff=list(map(int,prim.all_coeffs()[::-1]))
    if R.degree()!=4 or coeff[0]==0:return dict(status='not_quartic',minimal=coeff)
    return dict(status='quartic',minimal=coeff,curve=curve([0]+coeff,B))

def dispatch(r):
    op=r['op'];B=integer(r.get('bound',32))
    if B<1:raise ValueError('bound must be positive')
    verify=r.get('verify_forms',False)
    if op=='modular_sources':return modular_sources(r['level'],B)
    if op=='modular_curve':return modular_curve(r['level'],r['orbits'],B)
    if op=='local_wd':return local_wd(r['F'],r['N'],r['inertia'])
    if op=='ratio':return ratio_model(r['poly'],r['num'],r['den'],B)
    if op=='newforms':return gp('ravelForm',r['level'],B)
    if op=='recover':return recover(r['level'],r['coefficients'],r['height'])
    if op=='recover_product':return reverse_product(r['levels'],r['coefficients'],r['height'])
    if op=='elliptic':return elliptic(r['model'],B,verify)
    if op=='product':return split(r['left'],r['right'],B,verify)
    if op=='even':return even(*vec(r['cubic'],3),B,verify)
    if op=='genus2':return curve(r['P'],B,r.get('Q',[0]))
    if op=='euler':return expand({int(p):v for p,v in r['factors'].items()},B)
    raise ValueError('unknown operation')
if __name__=='__main__':
    src=json.load(sys.stdin)
    print(json.dumps([dispatch(r) for r in src] if isinstance(src,list) else dispatch(src),separators=(',',':')))
