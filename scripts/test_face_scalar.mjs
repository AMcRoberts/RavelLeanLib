// Ravel Project, various models. No external test libraries.
import assert from 'node:assert/strict'
import {execFileSync} from 'node:child_process'
import {mkdtempSync,readFileSync,writeFileSync,rmSync} from 'node:fs'
import {tmpdir} from 'node:os'
import {fileURLToPath} from 'node:url'
process.chdir(fileURLToPath(new URL('..',import.meta.url)))
const exe=process.env.FACE_ORACLE||'.lake/build/bin/face-oracle'
const dir=mkdtempSync(tmpdir()+'/scalar-check-')
process.on('exit',()=>rmSync(dir,{recursive:true,force:true}))
function run(q){
  writeFileSync(dir+'/query.json',JSON.stringify(q))
  return JSON.parse(execFileSync(exe,[dir+'/query.json'],{stdio:['ignore','pipe','pipe'],maxBuffer:64*1024*1024}))
}
const scalar=q=>run(q).adelic.field.scalar
const range=n=>Array.from({length:n},(_,i)=>i)
const id=n=>range(n).map(i=>range(n).map(j=>+(i===j)))
const square={rules:[[[0,0,1],[2],[0,3],[0]]],actions:[],ideals:[{K:[4,4,4,4],cells:[]}],queries:[],
  pulse:{cells:[[0,0,0,0],[1,0,0,0],[0,1,0,0],[1,1,0,0]],runs:[[],[0],[],[0,1,2,3]],holds:[[],[],[],[]]},
  adelic:{reference:[0],pairs:[],scalar:{targets:[3],via:[1],primes:[2,3],precision:3}}}
const sq=scalar(square),a=sq.runs[0].targets[0]
assert.equal(a.count,2)
assert.deepEqual(a.via,[1])
assert.deepEqual(a.roots,[[0,2,[1,1,0,0]]])
assert.deepEqual(a.diamonds,[[0,1,2,3,0,1,0]])
assert.deepEqual(a.smith,[1])
assert.equal(sq.runs[3].targets[0].count,0)
sq.joins[0].bySupport.sort((a,b)=>a[0][0]-b[0][0])
assert.deepEqual(sq.joins,[{cell:3,distinctPaths:3,bySupport:[[[0,2],2],[[1],1]]}])
assert.deepEqual(a.productSum,a.representative.map((row,i)=>row.map((v,j)=>v+a.alternative[i][j])))
assert.deepEqual(a.orderedPairSum,[[0,1,0,0],[1,0,0,0],[0,0,0,0],[0,0,0,0]])
square.adelic.scalar.scale=2
const doubled=scalar(square).runs[0].targets[0]
assert.deepEqual(doubled.smith,[4])
assert.deepEqual(doubled.firstDistinctPower,[[2,3],[3,1]])
assert.deepEqual(doubled.imageExponents,[[2,[0,0,1]],[3,[1,2,3]]])
square.adelic.scalar.generators=range(4).map(()=>id(2))
const flat=scalar(square).runs[0].targets[0]
assert.deepEqual(flat.relative,id(2))
assert.deepEqual(flat.smith,[])
assert.equal(flat.count,2)
assert.deepEqual(flat.alternative,[])
square.adelic.scalar.generators[1]=[[1,2],[2,4]]
assert.throws(()=>run(square),/unimodular/)
square.adelic.scalar.generators=[]
square.pulse.holds[0]=[0]
assert.throws(()=>run(square),/held ticks/)
square.pulse.holds[0]=[]
square.adelic.scalar.primes=[4]
assert.throws(()=>run(square),/not prime/)
square.adelic.scalar.primes=[2]
square.adelic.scalar.targets=[4]
assert.throws(()=>run(square),/unknown history cell/)
// More than a hundred billion possible orderings would overwhelm a list.
const big=structuredClone(square),dim=21
big.ideals[0].K=[dim+1,dim+1,4,4]
big.pulse={cells:range(dim*dim).map(k=>[k%dim,Math.floor(k/dim),0,0]),runs:[[]],holds:[[]]}
big.adelic.scalar={targets:[dim*dim-1],via:[10*dim+10],dag:false}
const large=scalar(big)
assert.equal(large.runs[0].targets[0].count,137846528820)
assert.equal(large.runs[0].targets[0].via[0],184756**2)
assert.equal(large.runs[0].nodes.length,0)
// Power-lattice and local-field quotients: det -6, then 36. Test a mixed continuation.
const q={rules:[[[0,1],[0,0,0,0,0,0]],[[1,0,0],[0]]],actions:[0,0],
  ideals:[{K:[20,20],cells:[]}],queries:[],adelic:{reference:[0],extraReferences:[[1]],pairs:[[1,0]],
  offsets:[[0,0],[1,0],[1,1],[7,1],[-1,-1]],scalar:{continuation:[1],primes:[5],precision:3}}}
const result=run(q).adelic,s=result.field.scalar
assert.deepEqual(s.levels.map(x=>x.det),[-6,36,-36])
assert.deepEqual(s.levels[0].places,[[2,1,2],[3,1,3]])
assert.deepEqual(s.marks.map(m=>[m.offset.join(),m.firstNonzero]),[['-1,-1',2],['0,0',-1],['1,0',1],['1,1',2],['7,1',-1]])
for(const t of s.marks)for(const [i,level] of s.levels.entries()){
  const rows=level.adjugate.map(row=>row.reduce((n,k,j)=>n+k*t.offset[j],0))
  assert.deepEqual(t.residues[i],level.places.map(([,,p])=>rows.map(z=>((z%p)+p)%p)))
}
assert.deepEqual([...new Set(s.localPlaces.map(l=>l.prime))],[2,3,5])
assert.deepEqual(result.extraReferences[0].field.scalar.levels,s.levels)
assert(s.localPlaces.some(l=>l.moduli.some(([h])=>h>0)))
for(const p of s.localPlaces)assert.equal(p.values.length,result.field.values.length)
// Reversed directive. Include an immediate coincidence and ensure absorption.
const f={rules:[[[0,1],[0]],[[1,0],[0]]],actions:[0,1,0],queries:[],ideals:q.ideals,
  adelic:{reference:[0],pairs:[],scalar:{contacts:[{left:0,right:1,offset:[0,0]},{left:1,right:1,offset:[0,0]}]}}}
const contacts=scalar(f).contacts
assert.deepEqual(contacts[0].enteredFraction,[[1,1],[0,1]])
assert.equal(contacts[0].edges.length,1)
assert.equal(contacts[1].edges.length,0)
assert.equal(contacts[1].states[0].coincident,1)
f.adelic.scalar.contacts[0].offset=[20,0]
assert.throws(()=>run(f),/positive overlap/)
// Exact prefix replay with distinct inner histories at one occupied face.
const pair={rules:[[[0,1],[0]]],actions:[0],queries:[{u:[1,0],kind:0}],
  ideals:[{K:[4,4],cells:[]},{K:[4,4],cells:[[0,0]]}],adelic:{reference:[0],pairs:[[0,1]],scalar:{}}}
const p=scalar(pair)
assert.deepEqual(p.pairs[0].states.map(x=>x.equal),[1,0])
assert.deepEqual(p.occurrences.map(x=>x[0].index),[1,0])
assert.deepEqual(p.pairs[0].states[1].correction,[[-1,1],[0,1]])
assert.deepEqual(p.pairs[0].states[1].accumulated,p.pairs[0].states[1].moving)
assert.notDeepEqual(p.pairs[0].states[0].relativePrefix,id(2))
// At equal field dates keep distinct origins even when the reference
// projects the alphabet to a field of smaller degree.
const tied={rules:[[[0,0,1],[1,1,0]]],actions:[],queries:[],ideals:q.ideals,
 pulse:{cells:[[0,0],[1,0],[0,1],[1,1]],runs:[[0]],holds:[[]]},
 adelic:{reference:[0],pairs:[],scalar:{targets:[3],via:[1,2],primes:[3]}}}
const tie=scalar(tied).runs[0].targets[0]
assert.equal(tie.count,2)
assert.deepEqual(tie.via,[1,1])
assert.equal(tie.roots.length,2)
const rich=structuredClone(q)
rich.actions=[1,0,1]
rich.adelic.scalar.contacts=[{left:0,right:1,offset:[0,0]}]
const mixed=scalar(rich).contacts[0]
for (const edge of mixed.edges){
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
// The collision fixture has two identical cuts reached in opposite orders.
const example=JSON.parse(readFileSync('research/collision/example.json'))
const s3=scalar(example),target=s3.runs[0].targets.at(-1)
assert.equal(target.count,1320)
assert.equal(target.via[0],504)
assert.equal(target.diamonds.length,168)
assert.equal(target.diamonds.filter(x=>!x[6]).length,92)
assert.deepEqual(s3.runs[3].targets,s3.runs[4].targets)
assert.equal(s3.joins.at(-1).distinctPaths,887205)
assert.deepEqual(target.smith,[1,1,1,1,1,1,1,1,1,2,2,2])
assert.deepEqual(target.imageExponents[0],[2,[9,21,33,45]])
// Independently enumerate the short path words for one endpoint.
const cells=new Map(s3.runs[0].nodes.map(t=>[t.cell,t]))
const mul=(a,b)=>a.map(r=>r.map((_,j)=>r.reduce((s,v,k)=>s+v*b[k][j],0)))
function* words(k,suffix=[]){
 const parents=cells.get(k).parents
 if(!parents.length)yield suffix
 for(const [p,j] of parents)yield* words(p,[j,...suffix])
}
let total=id(4).map(r=>r.map(()=>0)),num=0
for(const w of words(target.cell)){
 const product=w.reduce((t,j)=>mul(t,s3.generators[j]),id(4))
 total=total.map((r,i)=>r.map((v,j)=>v+product[i][j]))
 num++
}
assert.equal(num,1320)
assert.deepEqual(total,target.productSum)
// The quotient identifies zero-index translations before Tate evaluation.
const mod=(v,m)=>((v%m)+m)%m
function classFor(S,v){
 const mark=S.marks.findIndex(m=>m.offset.join()===v.join())
 assert(mark>=0)
 return S.realization.classes[S.realization.markClass[mark]]
}
const quotient=structuredClone(q)
quotient.adelic.offsets.push([7,-6],[-2,2],[0,-2])
const qs=scalar(quotient)
for(const [a,b] of [[[1,0],[7,-6]],[[0,0],[-2,2]],[[-1,-1],[0,-2]]])
 assert.deepEqual(classFor(qs,a),classFor(qs,b))
assert.notDeepEqual(classFor(qs,[1,0]),classFor(qs,[0,0]))
for(const cl of qs.realization.classes){
 assert.equal(cl.normalized.reduce((a,b)=>a+b),cl.indexSum)
 // Check all signed determinant factors at each power of [[1,6],[1,0]].
 let P=id(2)
 for(const places of cl.phases){
   P=mul(P,[[1,6],[1,0]])
   const [[a,b],[c,d]]=P,D=a*d-b*c,[x,y]=cl.normalized
   for(const [prime,k,inverse,digits] of places){
     const m=prime**k
     assert.equal(mod((D/m)*inverse,m),1)
     assert.deepEqual(digits,[d*x-b*y,a*y-c*x].map(v=>mod(v*inverse,m)))
   }
 }
}
quotient.adelic.scalar.axis=1
const otherAxis=scalar(quotient)
assert.deepEqual(otherAxis.realization.markClass,qs.realization.markClass)
assert.notDeepEqual(classFor(otherAxis,[1,0]).normalized,classFor(qs,[1,0]).normalized)
quotient.adelic.scalar.axis=2
assert.throws(()=>run(quotient),/invalid quotient axis/)
// Tied origins are independent summands. The root transport sums must
// reconstruct the original matrix, including cancellation.
const tie2=scalar(tied)
assert.equal(tie2.realization.rootThreads.length,2)
assert.deepEqual(tie.rootProducts.reduce((a,b)=>a.map((r,i)=>r.map((x,j)=>x+b[i][j]))),tie.productSum)
function checkThreads(S){
 const R=S.realization
 for(const t of R.rootThreads){
   const trg=S.runs[t.runIndex].targets[t.targetIndex],X=trg.rootProducts[t.rootIndex]
   assert.deepEqual(trg.roots[t.rootIndex][2],S.marks[t.mark].offset)
   assert.equal(t.classId,R.markClass[t.mark])
   const cl=R.classes[t.classId]
   const tensor=(q,m,pivot=false)=>q.map(w=>X.map((r,i)=>r.map((v,j)=>{
     const z=w*(v-(pivot&&i===j?X[0][0]:0))
     return m?mod(z,m):z||0
   })))
   assert.deepEqual(t.integral,tensor(cl.normalized))
   for(const [i,p] of R.primes.entries()){
     assert.deepEqual(t.digits[i],tensor(cl.normalized,p**R.precision))
     if(X.length===4)assert.deepEqual(t.principalTwo[i],tensor(cl.normalized,p**2,true))
   }
   assert.deepEqual(t.phaseDigits,cl.phases.map(layer=>layer.map(([p,k,,w])=>tensor(w,p**k))))
 }
}
checkThreads(tie2)
checkThreads(s3)
const far=s3.realization.rootThreads.filter(t=>t.targetIndex===8)
assert.equal(far[1].classId,far[3].classId)
assert.deepEqual(far[3].principalTwo,far[4].principalTwo)
for(const i of range(4))assert.notDeepEqual(far[1].principalTwo[i],far[3].principalTwo[i])
assert.deepEqual(s3.realization.classes[far[0].classId].normalized,[67,30,14,6])
// Nonunit, two genuine determinant primes, both torsion depths.
const mixedPulse=structuredClone(square)
mixedPulse.rules=[[[0,0,0,0,0,0,0,1],[0,2],[0,0,3],[0,0,0,0,0,0]]]
mixedPulse.pulse.runs=[[]]
mixedPulse.pulse.holds=[[]]
mixedPulse.adelic.scalar={targets:[3],precision:3}
const mp=scalar(mixedPulse)
assert.deepEqual(mp.realization.primes,[2,3])
checkThreads(mp)
assert.equal(mp.realization.rootThreads[0].phaseDigits[2].length,2)
mixedPulse.adelic.scalar.precision=1
const shallow=scalar(mixedPulse)
assert.deepEqual(shallow.realization.rootThreads[0].phaseDigits,mp.realization.rootThreads[0].phaseDigits.slice(0,1))
console.log('Scalar quotient, Tate and face Oracle regression checks passed')
