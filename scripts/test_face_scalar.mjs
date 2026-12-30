// Ravel Project, various models. No external test libraries.
import assert from 'node:assert/strict'
import {execFileSync} from 'node:child_process'
import {mkdtempSync,writeFileSync,rmSync} from 'node:fs'
import {tmpdir} from 'node:os'
import {fileURLToPath} from 'node:url'
process.chdir(fileURLToPath(new URL('..',import.meta.url)))
const exe=process.env.FACE_ORACLE||'.lake/build/bin/face-oracle'
const dir=mkdtempSync(tmpdir()+'/linear-check-')
process.on('exit',()=>rmSync(dir,{recursive:true,force:true}))
function run(q){
  writeFileSync(dir+'/query.json',JSON.stringify(q))
  return JSON.parse(execFileSync(exe,[dir+'/query.json'],{stdio:['ignore','pipe','pipe'],maxBuffer:64*1024*1024}))
}
const linear=q=>run(q).linear
const range=n=>Array.from({length:n},(_,i)=>i)
const id=n=>range(n).map(i=>range(n).map(j=>+(i===j)))
const mod=(v,m)=>((v%m)+m)%m
const matMul=(a,b)=>a.map(r=>r.map((_,j)=>r.reduce((s,v,k)=>s+v*b[k][j],0)))

// 1. Uniform finite-survival square and weighted tie-breaking
const square={rules:[[[0,0,1],[2],[0,3],[0]]],actions:[],ideals:[{K:[4,4,4,4],cells:[]}],queries:[],
  pulse:{cells:[[0,0,0,0],[1,0,0,0],[0,1,0,0],[1,1,0,0]],runs:[[],[0],[],[0,1,2,3]],holds:[[],[],[],[]]},
  linear:{targets:[3],via:[1],primes:[2,3],precision:3}}
const sq=linear(square),a=sq.runs[0].targets[0]
assert.equal(a.count,2)
assert.deepEqual(a.via,[1])
assert.deepEqual(a.roots,[[0,2,[1,1,0,0]]])
assert.deepEqual(a.diamonds,[[0,1,2,3,0,1,0]])
assert.deepEqual(a.smith,[1])
assert.equal(sq.runs[1].targets[0].count,2)
assert.equal(sq.runs[3].targets[0].count,0)
sq.joins[0].bySupport.sort((x,y)=>x[0][0]-y[0][0])
assert.deepEqual(sq.joins,[{cell:3,distinctPaths:4,bySupport:[[[0,2],2],[[1],2]]}])
assert.deepEqual(a.productSum,a.representative.map((row,i)=>row.map((v,j)=>v+a.alternative[i][j])))
assert.deepEqual(a.orderedPairSum,[[0,1,0,0],[1,0,0,0],[0,0,0,0],[0,0,0,0]])

const weightedSq=structuredClone(square)
weightedSq.linear.weights=[4,1,1,1]
const wsq=linear(weightedSq)
assert.equal(wsq.runs[1].targets[0].count,1)
wsq.joins[0].bySupport.sort((x,y)=>x[0][0]-y[0][0])
assert.deepEqual(wsq.joins,[{cell:3,distinctPaths:3,bySupport:[[[0,2],2],[[1],1]]}])

// 2. Scaling, unimodular custom transports, and negative input validation
square.linear.scale=2
const doubled=linear(square).runs[0].targets[0]
assert.deepEqual(doubled.smith,[4])
assert.deepEqual(doubled.firstDistinctPower,[[2,3],[3,1]])
assert.deepEqual(doubled.imageExponents,[[2,[0,0,1]],[3,[1,2,3]]])
square.linear.generators=range(4).map(()=>id(2))
const flat=linear(square).runs[0].targets[0]
assert.deepEqual(flat.relative,id(2))
assert.deepEqual(flat.smith,[])
assert.equal(flat.count,2)
assert.deepEqual(flat.alternative,[])
square.linear.generators[1]=[[1,2],[2,4]]
assert.throws(()=>run(square),/singular|unimodular/)
square.linear.generators[1]=[[1,0],[0,2]]
assert.throws(()=>run(square),/unimodular/)
square.linear.generators=[]
square.pulse.holds[0]=[0]
assert.throws(()=>run(square),/held ticks/)
square.pulse.holds[0]=[]
square.linear.primes=[4]
assert.throws(()=>run(square),/not prime/)
square.linear.primes=[2]
square.linear.targets=[4]
assert.throws(()=>run(square),/unknown history cell/)

// 3. Linear-time DAG aggregation over > 10^11 ordered paths (no path explosion)
const big=structuredClone(square),dim=21
big.ideals[0].K=[dim+1,dim+1,4,4]
big.pulse={cells:range(dim*dim).map(k=>[k%dim,Math.floor(k/dim),0,0]),runs:[[]],holds:[[]]}
big.linear={targets:[dim*dim-1],via:[10*dim+10],dag:false}
const large=linear(big)
assert.equal(large.runs[0].targets[0].count,137846528820)
assert.equal(large.runs[0].targets[0].via[0],184756**2)
assert.equal(large.runs[0].nodes.length,0)

// 4. Exact integer determinant levels, Wilson Equivalence quotient, and auxiliary places
const q={rules:[[[0,1],[0,0,0,0,0,0]],[[1,0,0],[0]]],actions:[0,0],
  ideals:[{K:[20,20],cells:[]}],queries:[],pairs:[],
  linear:{offsets:[[0,0],[1,0],[1,1],[7,1],[-1,-1]],continuation:[1],primes:[5],precision:3}}
const s=linear(q)
assert.deepEqual(s.levels.map(x=>x.det),[-6,36,-36])
assert.deepEqual(s.levels[0].places,[[2,1,2],[3,1,3]])
assert.deepEqual(s.marks.map(m=>[m.offset.join(),m.firstNonzero]),[['-1,-1',2],['0,0',-1],['1,0',1],['1,1',2],['7,1',-1]])
for(const t of s.marks)for(const [i,level] of s.levels.entries()){
  const rows=level.adjugate.map(row=>row.reduce((n,k,j)=>n+k*t.offset[j],0))
  assert.deepEqual(t.residues[i],level.places.map(([,,pe])=>rows.map(z=>mod(z,pe))))
}
assert.deepEqual(s.auxiliaryModuli,[125])
assert.deepEqual(s.realization.primes,[2,3,5])

// 5. Reversed finite-survival contacts and absorption
const f={rules:[[[0,1],[0]],[[1,0],[0]]],actions:[0,1,0],queries:[],ideals:q.ideals,
  linear:{contacts:[{left:0,right:1,offset:[0,0]},{left:1,right:1,offset:[0,0]}]}}
const contacts=linear(f).contacts
assert.deepEqual(contacts[0].enteredFraction,[1,1])
assert.equal(contacts[0].edges.length,1)
assert.equal(contacts[1].edges.length,0)
assert.equal(contacts[1].states[0].coincident,1)
f.linear.contacts[0].offset=[20,0]
assert.throws(()=>run(f),/positive overlap/)

// 6. Exact prefix replay with distinct inner histories at one occupied face
const pair={rules:[[[0,1],[0]]],actions:[0],queries:[{u:[1,0],kind:0}],
  ideals:[{K:[4,4],cells:[]},{K:[4,4],cells:[[0,0]]}],linear:{pairs:[[0,1]]}}
const p=linear(pair)
assert.deepEqual(p.pairs[0].states.map(x=>x.equal),[1,0])
assert.deepEqual(p.occurrences.map(x=>x[0].index),[1,0])
assert.deepEqual(p.pairs[0].states[1].correction,[[-1,1],[0,1]])
assert.deepEqual(p.pairs[0].states[1].accumulated,p.pairs[0].states[1].moving)
assert.deepEqual(p.pairs[0].states[0].relativePrefix,[[[1,1],[1,1]],[[0,1],[1,1]]])

// 7. Equal-score maximizing roots keep distinct origins; independent word sum check
const tied={rules:[[[0,0,1],[1,1,0]]],actions:[],queries:[],ideals:q.ideals,
  pulse:{cells:[[0,0],[1,0],[0,1],[1,1]],runs:[[0]],holds:[[]]},
  linear:{targets:[3],via:[1,2],primes:[3]}}
const tieS=linear(tied),tie=tieS.runs[0].targets[0]
assert.equal(tie.count,2)
assert.deepEqual(tie.via,[1,1])
assert.equal(tie.roots.length,2)
assert.deepEqual(tie.rootProducts.reduce((a,b)=>a.map((r,i)=>r.map((x,j)=>x+b[i][j]))),tie.productSum)

// Multi-step 4D grid comparing DAG productSum against brute-force path enumeration
const grid4={rules:[[[0,0,1],[2],[0,3],[0]]],actions:[],ideals:[{K:[8,8,4,4],cells:[]}],queries:[],
  pulse:{cells:range(16).map(k=>[k%4,Math.floor(k/4),0,0]),runs:[[],[0],[0,1],[0,1,4]],holds:[[],[],[],[]]},
  linear:{targets:[15],via:[5,10],primes:[2,3],precision:3}}
const g4=linear(grid4),g4Target=g4.runs[0].targets[0]
assert.equal(g4Target.count,20)
assert.equal(g4Target.diamonds.length,9)
const cells=new Map(g4.runs[0].nodes.map(t=>[t.cell,t]))
function* words(k,suffix=[]){
  const parents=cells.get(k).parents
  if(!parents.length)yield suffix
  for(const [pt,j] of parents)yield* words(pt,[j,...suffix])
}
let total=id(4).map(r=>r.map(()=>0)),num=0
for(const w of words(g4Target.cell)){
  const product=w.reduce((t,j)=>matMul(t,g4.generators[j]),id(4))
  total=total.map((r,i)=>r.map((v,j)=>v+product[i][j]))
  num++
}
assert.equal(num,g4Target.count)
assert.deepEqual(total,g4Target.productSum)

// 8. Rich mixed-action contact recurrence invariants
const rich=structuredClone(q)
rich.actions=[1,0,1]
rich.linear.contacts=[{left:0,right:1,offset:[0,0]}]
const mixed=linear(rich).contacts[0]
for(const edge of mixed.edges){
  const source=mixed.states[edge.source],target=mixed.states[edge.target]
  assert(!source.coincident)
  assert.equal(target.depth,source.depth+1)
  const rule=rich.rules[rich.actions[rich.actions.length-target.depth]]
  for(const i of [0,1]){
    const m=rule.map(word=>word.filter(x=>x===i).length)
    const mul=v=>v[0]*m[0]+v[1]*m[1],d=edge.leftCut[i]-edge.rightCut[i]
    assert.equal(target.offset[i],mul(source.offset)-d)
    assert.equal(target.prefixDifference[i],mul(source.prefixDifference)+d)
  }
}

// 9. Wilson Equivalence quotient realization & root thread transport checks
function classFor(S,v){
  const mark=S.marks.findIndex(m=>m.offset.join()===v.join())
  assert(mark>=0)
  return S.realization.classes[S.realization.markClass[mark]]
}
const quotient=structuredClone(q)
quotient.linear.offsets.push([7,-6],[-2,2],[0,-2])
const qs=linear(quotient)
for(const [x,y] of [[[1,0],[7,-6]],[[0,0],[-2,2]],[[-1,-1],[0,-2]]])
  assert.deepEqual(classFor(qs,x),classFor(qs,y))
assert.notDeepEqual(classFor(qs,[1,0]),classFor(qs,[0,0]))
for(const cl of qs.realization.classes){
  assert.equal(cl.normalized.reduce((a,b)=>a+b),cl.indexSum)
  let P=id(2)
  for(const places of cl.phases){
    P=matMul(P,[[7,6],[1,6]])
    const [[a0,b0],[c0,d0]]=P,D=a0*d0-b0*c0,[x,y]=cl.normalized
    for(const [prime,k,inverse,digits] of places){
      const m=prime**k
      assert.equal(mod((D/m)*inverse,m),1)
      assert.deepEqual(digits,[d0*x-b0*y,a0*y-c0*x].map(v=>mod(v*inverse,m)))
    }
  }
}
quotient.linear.axis=1
const otherAxis=linear(quotient)
assert.deepEqual(otherAxis.realization.markClass,qs.realization.markClass)
assert.notDeepEqual(classFor(otherAxis,[1,0]).normalized,classFor(qs,[1,0]).normalized)
quotient.linear.axis=2
assert.throws(()=>run(quotient),/invalid quotient axis/)

function checkThreads(S){
  const R=S.realization
  for(const t of R.rootThreads){
    const trg=S.runs[t.runIndex].targets[t.targetIndex],X=trg.rootProducts[t.rootIndex]
    assert.deepEqual(trg.roots[t.rootIndex][2],S.marks[t.mark].offset)
    assert.equal(t.classId,R.markClass[t.mark])
    const cl=R.classes[t.classId]
    const tensor=(qv,m,pivot=false)=>qv.map(w=>X.map((r,i)=>r.map((v,j)=>{
      const z=w*(v-(pivot&&i===j?X[0][0]:0))
      return m?mod(z,m):z||0
    })))
    assert.deepEqual(t.integral,tensor(cl.normalized))
    for(const [i,pr] of R.primes.entries()){
      assert.deepEqual(t.digits[i],tensor(cl.normalized,pr**R.precision))
      if(X.length===4)assert.deepEqual(t.principalTwo[i],tensor(cl.normalized,pr**2,true))
    }
    assert.deepEqual(t.phaseDigits,cl.phases.map(layer=>layer.map(([pr,k,,w])=>tensor(w,pr**k))))
  }
}
checkThreads(tieS)
checkThreads(g4)

// 10. Nonunit reference, multiple determinant primes, and finite precision truncation
const mixedPulse=structuredClone(square)
mixedPulse.rules=[[[0,0,0,0,0,0,0,1],[0,2],[0,0,3],[0,0,0,0,0,0]]]
mixedPulse.pulse.runs=[[]]
mixedPulse.pulse.holds=[[]]
mixedPulse.linear={targets:[3],precision:3}
const mp=linear(mixedPulse)
assert.deepEqual(mp.realization.primes,[2,3])
checkThreads(mp)
assert.equal(mp.realization.rootThreads[0].phaseDigits[2].length,2)
mixedPulse.linear.precision=1
const shallow=linear(mixedPulse)
assert.deepEqual(shallow.realization.rootThreads[0].phaseDigits,mp.realization.rootThreads[0].phaseDigits.slice(0,1))
console.log('Linear finite-survival & Wilson Equivalence face-oracle regression checks passed')

// Receiver-local time and two dated waits on a non-unit chart.
const receiverQuery = {rule:[3,1,1,2],steps:[[10,3,1,0],[4,1,0,1],[5,1,0,0],[6,2,0,0]],
  receiver:[22,7,1,3],axis:2,records:[[[14,5,1,1],[18,5,1,2]],[[18,6,1,2],[26,7,1,4]]],tick:[5,1,0,0]}
assert.deepEqual(run({receiverQuery}), {
  tick:receiverQuery.tick,consumption:[13,4,1,2],corrected:[5,2,1,0],
  shifts:[[[14,5,1,1],[4,1,0,1]],[[18,6,1,2],[4,1,0,1]]],
  views:[{axes:[0,1,2,3],rawTwice:0,waitingTwice:9,maskedTwice:7,starTwice:10}]
})
const five = run({receiverQuery:{rule:[2,0,0,0,1],
  steps:[[8,4,2,1,0],[0,0,0,0,1],[1,0,0,0,0],[2,1,0,0,0],[4,2,1,0,0]],
  receiver:[24,12,5,2,12],axis:2,records:[],tick:[1,0,0,0,0]}})
assert.deepEqual(five.views.map(v=>v.axes),[[0,1,2,3],[0,1,2,4],[0,2,3,4],[1,2,3,4]])
console.log('Direct receiver checks passed')
