import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicATGHistory

namespace Foundations.NumberTheory.AbelianSurfaces.CyclicCut
open LocalHecke Matrix PointCounts.GlobalGLn PointCounts.GLOrbitTransport
open PointCounts.GlobalGLn.Challenge ATG ATG.Phase Scalar.Places Scalar.Betti
open NumberField RamanujanBound.Statement Foundations.Logic.Survival
open scoped Classical NumberField.AdeleRing
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
variable {n : ℕ} [NeZero n] (w : LocalHecke.Prime) {S : Finset LocalHecke.Prime}
local notation "Rows" => HeckeConstraint n S
local notation "G" => GL (Fin n) 𝔸[ℚ]
local notation "Steps" => List (CentralStep n S)
local notation "Addr" => Address n S
open Filter Topology
open private archEmbed arch_archEmbed finite_archEmbed finiteEmbed finite_finiteEmbed
  arch_finiteEmbed finiteEmbed_mul continuous_archEmbed continuous_finiteEmbed
  from Foundations.NumberTheory.AbelianSurfaces.PointCounts.GLOrbitTransport

local notation "A" => GL (Fin n) ℝ
local notation "K" => integralLevelGL n


open private secondCountableAdele from Foundations.NumberTheory.AbelianSurfaces.PointCounts.GLOrbitTransport
namespace Individual
local notation "P" => LocalHecke.Prime

/- One history indexed only by the cut. Every labelled endpoint and
continuation is stationary after its own finite cutoff. No value is
chosen separately for a later reader. -/
attribute [local instance] routeFinite

theorem exact_site_core (hw : w ∈ S) (hn : 1 < n) :
    ∃ (α : P → Fin n → ℂ) (d : ℕ → Sites n) (f : G → ℂ),
      (∀ m, IsCuspForm (stage w (d m)).val ∧ (stage w (d m)).val 1 = 1) ∧
      (∀ x : List Addr, ∀ ts : List Rows, ∃ k, ∀ m ≥ k,
        (∀ y ∈ sites (endAtPath x) ts, (stage w (d m)).val y = f y) ∧
        (word ts (stage w (d m))).val (endAtPath x) = rawWord ts f (endAtPath x)) ∧
      (∀ T : Finset P, ∃ r t : Rows, r.j = 1 ∧ t.j = n-1 ∧ r.p = t.p ∧ r.p ∉ T ∧
        ∃ (s b : r.Sheet) (a h : t.Sheet), ¬ returnsTo r t s a ∧ ¬ returnsTo r t b h ∧
          f (point r s * point t a) ≠ f (point r b * point t h)) ∧
      ∀ σ : Reader, let g := σ.field fun m => stage w (d m)
        g 1 = 1 ∧ FiniteCancellation w g ∧ IsCuspidal g ∧
        (∀ γ y, g (ratAdele n γ * y) = g y) ∧
        (∀ p ∉ S, IsUnramified p g) ∧
        (∀ y, Continuous (fun b : FiniteGL n => g (atFinite y b))) ∧
        (∀ q : Rows, q.j = n → ∀ y, equation g α q y) ∧
        (∀ ts : List Rows, rawWord ts g 1 = profile α ts) ∧
        (∀ x : List Addr, ∀ ts : List Rows,
          rawWord ts g (endAtPath x) = rawWord ts f (endAtPath x)) ∧
        (∀ x : List Addr, ∀ ts : List Rows,
          (∑ a : Route ts, ∑ b : Route ts with accepted ts a b,
            g (endAtPath x * walk ts b)) = rawWord ts f (endAtPath x)) ∧
        (∀ r t : Rows, r.j = 1 → t.j = n-1 → r.p = t.p →
          ∀ ts : List Rows, outside r t ts g 1 =
            (r.expected α * t.expected α - (r.degree : ℂ)) * profile α ts) ∧
        ∀ T : Finset P, ¬ CommonOutside S T g := by
  obtain ⟨α,b,h⟩ := exact_history_core w hw hn ∅
  obtain ⟨ρ⟩ := reader_exists
  obtain ⟨e,_,_,_,one,_,_,_,_,_,_,root,_,diff⟩ := h ρ
  let φ := fun m => stage w (e m)
  let f := ρ.field φ
  let E := fun m => insert (1:G) (ends (blocks n S m))
  choose a ha using fun m => ρ.window φ m (E m)
  let d := fun m => (a m).sum fun i z => z • e i.val
  have read (m : ℕ) (y : G) (hy : y ∈ E m) : (stage w (d m)).val y = f y :=
    (combine w (fun i : {l : ℕ // m ≤ l} => e i.val) (a m) y).trans (ha m y hy)
  have norm (m : ℕ) : (stage w (d m)).val 1 = 1 :=
    (read m 1 (Finset.mem_insert_self _ _)).trans one
  have fixed (x : List Addr) (ts : List Rows) : ∃ k, ∀ m ≥ k,
      (∀ y ∈ sites (endAtPath x) ts, (stage w (d m)).val y = f y) ∧
      (word ts (stage w (d m))).val (endAtPath x) = rawWord ts f (endAtPath x) := by
    obtain ⟨k,hk⟩ := covers_sites (ancestor x ++ ts)
    refine ⟨k,fun m hm => ?_⟩
    have exactAt (y) (hy : y ∈ sites (endAtPath x) ts) : (stage w (d m)).val y = f y :=
      read m _ (Finset.mem_insert_of_mem (hk m hm _ (path_mem x ts _ hy)))
    exact ⟨exactAt,sites_agree _ _ _ _ exactAt⟩
  refine ⟨α,d,f,?_,fixed,diff,?_⟩
  · intro m
    obtain ⟨co,bd,left,z⟩ := (stage w (d m)).property
    exact ⟨⟨fun h => one_ne_zero ((norm m).symm.trans (congrFun h 1)),co,bd,left,z⟩,norm m⟩
  intro σ g
  have exactAt (x : List Addr) (ts : List Rows) :
      rawWord ts g (endAtPath x) = rawWord ts f (endAtPath x) := by
    obtain ⟨k,hk⟩ := fixed x ts
    unfold g
    rw [read_word]
    exact (σ.agrees (y:=fun _ => rawWord ts f (endAtPath x)) k
      (fun m hm => (hk m hm).2)).trans (σ.constant _)
  have first (ts : List Rows) : rawWord ts g 1 = profile α ts :=
    (exactAt [] ts).trans (root ts)
  have ur (p) (hp : p ∉ S) (m : ℕ) :
      IsUnramified p (stage w (d m)).val := blend_unramified w hw _ p hp
  have atOne : g 1 = 1 := first []
  refine ⟨atOne,cancel w d σ,cusp w d σ,σ.left _,fun p hp => σ.unramified _ p (ur p hp),
    finite_cont w d σ,?_,first,exactAt,
    fun x ts => (exact_filter ts g (endAtPath x)).trans (exactAt x ts),?_,?_⟩
  · intro q hq y
    have unit : q.expected α = 1 := by
      apply Eq.symm
      have a := first [q]
      have e₁ : rawWord [q] g 1 = 1 := by
        unfold g
        rw [read_word]
        have v (m : ℕ) : (word [q] (stage w (d m))).val 1 = 1 := by
          change (sheets q (stage w (d m))).val 1 = 1
          rw [central_action q hq _ (ur _ q.hp m)]
          exact (blend_global w _ _ _).trans (norm m)
        exact (congrArg σ.L (funext v)).trans (σ.constant _)
      exact e₁.symm.trans (a.trans (mul_one _))
    refine σ.apply_equation _ α q y (ur _ q.hp) 0 (fun m _ => ?_)
    rw [equation,as_sum _ _ (ur _ q.hp m),central_action q hq _ (ur _ q.hp m),unit,one_mul]
    exact blend_global w _ _ _
  · intro r t hr ht same ts
    have eq : outside r t ts g 1 = rawWord (r::t::ts) g 1 - (r.degree : ℂ) * rawWord ts g 1 :=
      split_return w hw d σ r t hr ht same ts 1
    rw [eq,first,first,sub_mul]
    exact congrArg (· - (r.degree : ℂ) * profile α ts)
      (mul_assoc (r.expected α) (t.expected α) (profile α ts)).symm
  intro T flat
  obtain ⟨r,t,hr,ht,same,away,s,b,a,h,ha,hb,ne⟩ := diff T
  obtain ⟨v,hv⟩ := flat r t hr ht same away
  have endEq (i : r.Sheet) (l : t.Sheet) :
      g (point r i * point t l) = f (point r i * point t l) := by
    have eq := exactAt [⟨t,l⟩,⟨r,i⟩] []
    rw [endAtPath,endAtPath,endAtPath,one_mul] at eq
    exact eq
  exact ne ((endEq s a).symm.trans ((hv s a ha).trans ((hv b h hb).symm.trans (endEq b h))))

theorem exact_sites (hw : w ∈ S) (hn : 1 < n) :
    ∃ (α : P → Fin n → ℂ) (d : ℕ → Sites n) (f : G → ℂ),
      (∀ m, IsCuspForm (stage w (d m)).val ∧ (stage w (d m)).val 1 = 1) ∧
      (∀ x : List Addr, ∀ ts : List Rows, ∃ k, ∀ m ≥ k,
        (∀ y ∈ sites (endAtPath x) ts, (stage w (d m)).val y = f y) ∧
        (word ts (stage w (d m))).val (endAtPath x) = rawWord ts f (endAtPath x)) ∧
      (∀ T : Finset P, ∃ r t : Rows, r.j = 1 ∧ t.j = n-1 ∧ r.p = t.p ∧ r.p ∉ T ∧
        ∃ (s b : r.Sheet) (a h : t.Sheet), ¬ returnsTo r t s a ∧ ¬ returnsTo r t b h ∧
          f (point r s * point t a) ≠ f (point r b * point t h)) ∧
      ∀ σ : Reader, let g := σ.field fun m => stage w (d m)
        g 1 = 1 ∧ FiniteCancellation w g ∧ IsCuspidal g ∧
        (∀ γ y, g (ratAdele n γ * y) = g y) ∧
        (∀ p ∉ S, IsUnramified p g) ∧
        (∀ y, Continuous (fun b : FiniteGL n => g (atFinite y b))) ∧
        (∀ q : Rows, q.j = n → ∀ y, equation g α q y) ∧
        (∀ ts : List Rows, rawWord ts g 1 = profile α ts) ∧
        (∀ x : List Addr, ∀ ts : List Rows,
          rawWord ts g (endAtPath x) = rawWord ts f (endAtPath x)) ∧
        (∀ x : List Addr, ∀ ts : List Rows,
          (∑ a : Route ts, ∑ b : Route ts with accepted ts a b,
            g (endAtPath x * walk ts b)) = rawWord ts f (endAtPath x)) ∧
        (∀ r t : Rows, r.j = 1 → t.j = n-1 → r.p = t.p →
          ∀ ts : List Rows, outside r t ts g 1 =
            (r.expected α * t.expected α - (r.degree : ℂ)) * profile α ts) ∧
        (∀ T : Finset P, ¬ CommonOutside S T g) ∧
        ∀ (U : Finset A) (X : Finset G), ∃ ψ : spherical n S,
          IsCuspForm ψ.val.val ∧ ψ.val.val 1 = 1 ∧
          glAdelicExtend (frameChart ψ.val.val) = ψ.val.val ∧
          ∀ x ∈ X, ∀ y ∈ frameOrbit U, ψ.val.val (y*x) = g (y*x) := by
  obtain ⟨α,d,f,live,fixed,diff,run⟩ := exact_site_core w hw hn
  refine ⟨α,d,f,live,fixed,diff,fun σ => ?_⟩
  obtain ⟨one,can,cus,left,good,fc,top,root,eq,filter,out,contrast⟩ := run σ
  exact ⟨one,can,cus,left,good,fc,top,root,eq,filter,out,contrast,chart w hw d σ one⟩

/-- The literal simultaneous two-step formula already rules out the
requested continuous normalized native reader, without any additional
assumption on the later words or the way the sites were selected. -/
theorem uniform_formula_excluded (hw : w ∈ S) (hn : 1 < n) :
    ¬ ∃ (α : P → Fin n → ℂ) (F : Finset P) (e : ℕ → Sites n) (ρ : Reader),
      let f := ρ.field fun m => stage w (e m)
      f 1 = 1 ∧ Continuous f ∧
      ∀ r t : Rows, r.j = 1 → t.j = n-1 → r.p = t.p → r.p ∉ F →
        ∀ (s : r.Sheet) (a : t.Sheet), ∀ g ∈ orbitAt w S (point r s * point t a),
          f g = if returnsTo r t s a then 1 else
            (r.expected α * t.expected α / r.degree - 1) / ((t.degree - 1 : ℕ) : ℂ) := by
  rintro ⟨α,F,e,ρ,one,co,law⟩
  refine outside_continuity_test w hn hw F e ρ (one.trans_ne one_ne_zero) ?_ co
  intro r t hr ht same away
  refine ⟨(r.expected α * t.expected α / r.degree - 1) / ((t.degree - 1 : ℕ) : ℂ),
    fun s a miss => ?_⟩
  exact (law r t hr ht same away s a _ (orbit_self w S _)).trans (if_neg miss)

#print axioms uniform_formula_excluded
#print axioms exact_sites
end Individual
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut

namespace ATGExactAudit
open Lean Foundations.NumberTheory.AbelianSurfaces.CyclicCut.Individual
private partial def visit (env : Environment) (root : Name) : StateM NameSet Unit := do
  if (← get).contains root then return
  modify (·.insert root)
  if let some c := env.find? root then
    for n in c.getUsedConstantsAsSet do
      if n.toString.contains "Foundations." then visit env n

set_option maxHeartbeats 5000000 in
run_cmd do
  let env ← getEnv
  for root in [``uniform_formula_excluded,``exact_sites] do
    let names := ((visit env root).run {}).2.toList
    for target in [``Foundations.Logic.Survival.complete_survival,
        ``Foundations.Logic.CapacityRank.stabilize, ``finite_test, ``residue_thread,
        ``prime_slot, ``shear_slot] do
      unless names.contains target do throwError "Missing {target} from {root}"
    if root == ``exact_sites then
      for target in [``exact_filter,``repair_sites,``exact_history_core,``joint_cut] do
        unless names.contains target do throwError "Missing {target} from {root}"
    let hits := names.filter fun name =>
      ["Galois","Faltings","Asymptotics","cusp_test","sample_params","sample_site",
       "same_unipotent","recurrent_zero","scale_read","constant_shear","close_pairs"].any
        fun key => name.toString.contains key
    unless hits.isEmpty do throwError "Unexpected inputs to {root}: {hits}"
    logInfo m!"{root} passed the ATG dependency audit ({names.length} project declarations)."
end ATGExactAudit
