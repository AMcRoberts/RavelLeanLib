import Foundations.NumberTheory.AbelianSurfaces.PointCounts.SingularHecke

/-! Run complete survival on an evaluation basis chosen before the cusp
and Hecke projections. The empty address is the zero vector, so loss of
the last nonzero evaluation is detected as well as mergers. -/
namespace Foundations.NumberTheory.AbelianSurfaces.PointCounts.GLOrbitTransport
open Scalar Scalar.Betti Scalar.Places Scalar.ArithmeticDiagram ATG LocalHecke
open NumberField IsDedekindDomain Matrix RamanujanBound.Statement
open PointCounts.GlobalGLn PointCounts.GlobalGLn.Challenge
open Foundations.Logic.Survival
open scoped Classical NumberField.AdeleRing
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {n N : ℕ} (F : Fin N → GL (Fin n) ℝ → integralLevelGL n → ℂ)
    (S : Finset (HeightOneSpectrum (𝓞 ℚ))) (α : HeightOneSpectrum (𝓞 ℚ) → Fin n → ℂ)

abbrev EvSpace := Submodule.span ℂ (Set.range (adelicEv F))
abbrev width := Module.finrank ℂ (EvSpace F)

theorem evaluation_basis :
    ∃ g : Fin (width F) → GL (Fin n) 𝔸[ℚ],
      LinearIndependent ℂ (adelicEv F ∘ g) ∧
      Submodule.span ℂ (Set.range (adelicEv F ∘ g)) = EvSpace F ∧ width F ≤ N := by
  obtain ⟨v,mem,span,ind⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ (Set.range (adelicEv F))
  choose g eq using mem
  have same : adelicEv F ∘ g = v := funext eq
  refine ⟨g,same.symm ▸ ind,?_,?_⟩
  · rw [same]; exact span
  · exact (Submodule.finrank_le (EvSpace F)).trans (Module.finrank_fin_fun ℂ).le

variable (g : Fin (width F) → GL (Fin n) 𝔸[ℚ])

def samples : Option (Fin (width F)) → Fin N → ℂ
  | none => 0
  | some i => adelicEv F (g i)

abbrev Pairs (k : ℕ) := ↥(differences F S α (samples F g) k)

abbrev PairThread := Thread (L := Pairs F S α g) (forgetSwap F S α (samples F g))

/-- No mark is prescribed. Stabilization bounds the first possible
exhaustion by the number of original coordinates. -/
theorem finite_choice :
    CompleteSurvival.{0,0} (L := Pairs F S α g) (forgetSwap F S α (samples F g)) ∧
    (Nonempty (PairThread F S α g) ∨
      ∃ m ≤ N, FirstEmpty (Pairs F S α g) m ∧
        ∀ i, (cuspKernel F).mkQ (adelicEv F (g i)) ∈ relations F S α m) := by
  obtain ⟨cs,alt⟩ := complete_survival.{0,0} (L := Pairs F S α g)
    (forgetSwap F S α (samples F g))
  refine ⟨cs,?_⟩
  rcases alt with live | ⟨⟨m,first,_⟩,_⟩
  · exact Or.inl live
  have cut : m ≤ N := by
    by_contra h
    obtain ⟨p⟩ := first.1 N (lt_of_not_ge h)
    obtain ⟨t,_,_⟩ := (swap_survival F S α (samples F g)).2 N le_rfl p
    exact (first.2 m le_rfl).false (t.val m)
  refine Or.inr ⟨m,cut,first,fun i => ?_⟩
  by_contra outside
  apply (first.2 m le_rfl).false
  refine ⟨(some i,none),?_⟩
  change (cuspKernel F).mkQ (adelicEv F (g i) - 0) ∉ relations F S α m
  rw [sub_zero]
  exact outside

open private adelicEigenformOfLinearFunctional from Foundations.NumberTheory.AbelianSurfaces.PointCounts.GLOrbitTransport

/-- Apply finite survival to the complete observation space. One thread
provides a normalization point. The very same functional separates every
pair surviving in the chosen basis. In the other branch a single finite
table absorbs all evaluations, including points outside the basis. -/
theorem extract_family
    (hZ : ∀ i (γ : GL (Fin n) ℚ) (hγ : ratFinite n γ ∈ integralLevelGL n)
      (a : GL (Fin n) ℝ) (k : integralLevelGL n),
      F i (ratArch n γ * a) (⟨ratFinite n γ, hγ⟩ * k) = F i a k)
    (hcont : ∀ i, Continuous (fun p : GL (Fin n) ℝ × integralLevelGL n => F i p.1 p.2))
    (hbd : ∀ i, ∃ C, ∀ (a : GL (Fin n) ℝ) (k : integralLevelGL n), ‖F i a k‖ ≤ C)
    (hunr : ∀ i, ∀ p ∉ S, ∀ (u : glK p n) (a : GL (Fin n) ℝ) (k : integralLevelGL n),
      F i a (k * embedIntegralGL n p u) = F i a k)
    :
    ∃ g : Fin (width F) → GL (Fin n) 𝔸[ℚ],
      LinearIndependent ℂ (adelicEv F ∘ g) ∧
      Submodule.span ℂ (Set.range (adelicEv F ∘ g)) = EvSpace F ∧
      ((∃ t : PairThread F S α g, ∃ e : FormsOfAllRanks.Statement.Eigenform n ℚ,
        e.S = S ∧ e.α = α ∧
        (∃ i, e.φ (g i) = 1) ∧
        let val := fun a : Option (Fin (width F)) => a.elim (0:ℂ) (e.φ ∘ g)
        val (t.val N).val.1 ≠ val (t.val N).val.2 ∧
        ∀ a b, val a ≠ val b ↔ (a,b) ∈ differences F S α (samples F g) N) ∨
       ∃ m ≤ N, FirstEmpty (Pairs F S α g) m ∧
         ∀ x, (cuspKernel F).mkQ (adelicEv F x) ∈ relations F S α m) := by
  obtain ⟨g,ind,span,_⟩ := evaluation_basis F
  refine ⟨g,ind,span,?_⟩
  rcases (finite_choice F S α g).2 with liveThread | ⟨m,cut,first,all⟩
  · obtain ⟨t⟩ := liveThread
    obtain ⟨L,rows,sep⟩ := simultaneous_readout F S α (samples F g)
    let p := t.val N
    have diff := (sep p.val.1 p.val.2).mpr p.property
    have live : ∃ i, L (adelicEv F (g i)) ≠ 0 := by
      by_contra h
      have no (a) : L (samples F g a) = 0 := by
        cases a with
        | none => exact map_zero L
        | some i => exact Classical.byContradiction fun nz => h ⟨i,nz⟩
      exact diff ((no _).trans (no _).symm)
    obtain ⟨i,nz⟩ := live
    let c := (L (adelicEv F (g i)))⁻¹
    have norm : (c • L) (adelicEv F (g i)) = 1 := inv_mul_cancel₀ nz
    have kill (r) : (c • L) (adelicRowVec F S α r) = 0 := by
      rw [LinearMap.smul_apply,rows,smul_zero]
    obtain ⟨e,hS,hα,_,eval⟩ :=
      adelicEigenformOfLinearFunctional F hZ hcont hbd S hunr α (g i) (c • L) norm kill
    refine Or.inl ⟨t,e,hS,hα,⟨i,(eval _).trans norm⟩,?_⟩
    intro val
    have value (a) : val a = c * L (samples F g a) := by
      cases a with
      | none => change 0 = c * L 0; rw [map_zero,mul_zero]
      | some j => exact eval (g j)
    have detect (a b) : val a ≠ val b ↔ (a,b) ∈ differences F S α (samples F g) N := by
      rw [value,value,Ne,mul_right_inj' (show c ≠ 0 from inv_ne_zero nz)]
      exact sep a b
    exact ⟨(detect _ _).mpr p.property,detect⟩
  · refine Or.inr ⟨m,cut,first,fun x => ?_⟩
    have contain : EvSpace F ≤ (relations F S α m).comap (cuspKernel F).mkQ := by
      rw [← span]
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact all i
    exact contain (Submodule.subset_span (Set.mem_range_self x))

abbrev observed (x : GL (Fin n) 𝔸[ℚ]) := finalMap F S α (adelicEv F x)
abbrev survivingSpace := Submodule.span ℂ (Set.range (observed F S α))
abbrev survivingRank := Module.finrank ℂ (survivingSpace F S α)

theorem coordinate_survival (x : GL (Fin n) 𝔸[ℚ]) (nz : observed F S α x ≠ 0) :
    ∃! t : Thread (L := fun k => ↥(differences F S α (mark F x) k))
      (forgetSwap F S α (mark F x)), ∀ k, (t.val k).val = (true,false) := by
  have p : (true,false) ∈ differences F S α (mark F x) N := by
    intro mem
    change (cuspKernel F).mkQ (adelicEv F x - 0) ∈ relations F S α N at mem
    rw [sub_zero] at mem
    exact nz ((Submodule.Quotient.mk_eq_zero _).mpr mem)
  let down := forgetSwap F S α (mark F x)
  have cs := (swap_survival F S α (mark F x)).1
  have each (k : ℕ) : Nonempty ↥(differences F S α (mark F x) k) := by
    refine ⟨⟨(true,false),?_⟩⟩
    intro hit
    apply p
    rcases le_total k N with le|le
    · exact relations_mono F S α le hit
    rw [← relations_fixed F S α k le]
    exact hit
  obtain ⟨t⟩ := cs.existence.mpr each
  have fixed (b : Thread (L := fun k => ↥(differences F S α (mark F x) k)) down) (k : ℕ) :
      (b.val k).val = (b.val 0).val := by
    induction k with
    | zero => rfl
    | succ k ih => exact (congrArg Subtype.val (b.property k)).trans ih
  have diff : (t.val 0).val.1 ≠ (t.val 0).val.2 := by
    intro eq
    apply (t.val 0).property
    rw [eq,sub_self,map_zero]
    exact Submodule.zero_mem _
  have orient : ∃ b : Thread (L := fun k => ↥(differences F S α (mark F x) k)) down,
      (b.val 0).val = (true,false) := by
    by_cases h : (t.val 0).val = (true,false)
    · exact ⟨t,h⟩
    have rev : (t.val 0).val = (false,true) := by
      generalize (t.val 0).val = q at diff h ⊢
      obtain ⟨a,b⟩ := q
      cases a <;> cases b <;> simp at diff h ⊢
    let b : Thread (L := fun k => ↥(differences F S α (mark F x) k)) down :=
      ⟨fun k => reverseSwap F S α (mark F x) k (t.val k),
        fun k => congrArg (reverseSwap F S α (mark F x) k) (t.property k)⟩
    exact ⟨b,congrArg Prod.swap rev⟩
  obtain ⟨b,hb⟩ := orient
  exact ⟨b,fun k => (fixed b k).trans hb,fun c hc =>
    Subtype.ext (funext fun k => Subtype.ext ((hc k).trans ((fixed b k).trans hb).symm))⟩

/-- A full interpolation family, with no hand-picked pair. Dimension zero
is recorded by the vanishing of every projected evaluation. -/
theorem surviving_basis
    (hZ : ∀ i (γ : GL (Fin n) ℚ) (hγ : ratFinite n γ ∈ integralLevelGL n)
      (a : GL (Fin n) ℝ) (k : integralLevelGL n),
      F i (ratArch n γ * a) (⟨ratFinite n γ, hγ⟩ * k) = F i a k)
    (hcont : ∀ i, Continuous (fun p : GL (Fin n) ℝ × integralLevelGL n => F i p.1 p.2))
    (hbd : ∀ i, ∃ C, ∀ (a : GL (Fin n) ℝ) (k : integralLevelGL n), ‖F i a k‖ ≤ C)
    (hunr : ∀ i, ∀ p ∉ S, ∀ (u : glK p n) (a : GL (Fin n) ℝ) (k : integralLevelGL n),
      F i a (k * embedIntegralGL n p u) = F i a k)
    :
    let d := survivingRank F S α
    ∃ (x : Fin d → GL (Fin n) 𝔸[ℚ]) (e : Fin d → FormsOfAllRanks.Statement.Eigenform n ℚ),
      (∀ i, (e i).S = S) ∧ (∀ i, (e i).α = α) ∧
      (∀ i j, (e i).φ (x j) = if j = i then 1 else 0) ∧
      LinearIndependent ℂ (fun i => (e i).φ) ∧
      (∀ i, ∃! t : Thread (L := fun k => ↥(differences F S α (mark F (x i)) k))
        (forgetSwap F S α (mark F (x i))), ∀ k, (t.val k).val = (true,false)) ∧
      (d = 0 → ∀ g, observed F S α g = 0) := by
  intro d
  obtain ⟨v,mem,span,ind⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ
    (Set.range (observed F S α))
  choose x eq using mem
  let b := Module.Basis.span ind
  have select (i : Fin d) : ∃ L : (Fin N → ℂ) →ₗ[ℂ] ℂ,
      (∀ j, L (adelicEv F (x j)) = if j = i then 1 else 0) ∧
      ∀ r, L (adelicRowVec F S α r) = 0 := by
    obtain ⟨l,hl⟩ := (b.coord i).exists_extend
    refine ⟨l.comp (finalMap F S α),fun j => ?_,fun r => ?_⟩
    · change l (observed F S α (x j)) = _
      rw [eq j]
      have h := LinearMap.congr_fun hl (b j)
      change l (b j).val = (b.coord i) (b j) at h
      rw [show (b j).val = v j from Module.Basis.coe_span_apply ind j] at h
      rw [h]
      simp [Module.Basis.coord_apply,Finsupp.single_apply,eq_comm]
    have z : finalMap F S α (adelicRowVec F S α r) = 0 := by
      cases r with
      | hecke p hp π hπ j lo hj g => exact equation F S α ⟨p,hp,π,hπ,j,lo,hj,g⟩
      | cusp k lo hi g meas borel μ haar => exact parabolic_zero F S α ⟨k,lo,hi,g,meas,borel,μ,haar⟩
    rw [LinearMap.comp_apply,z,map_zero]
  choose L norm kill using select
  let E (i : Fin d) := adelicEigenformOfLinearFunctional F hZ hcont hbd S hunr α
    (x i) (L i) ((norm i i).trans (if_pos rfl)) (kill i)
  let e (i : Fin d) := (E i).val
  have interp (i j : Fin d) : (e i).φ (x j) = if j = i then 1 else 0 :=
    ((E i).property.2.2.2 _).trans (norm i j)
  refine ⟨x,e,fun i => (E i).property.1,fun i => (E i).property.2.1,interp,?_,?_,?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro c zero i
    have h := congrFun zero (x i)
    simpa only [Finset.sum_apply,Pi.smul_apply,interp,smul_eq_mul,mul_ite,mul_one,mul_zero,
      Finset.sum_ite_eq,Finset.mem_univ,if_true,Pi.zero_apply] using h
  · intro i
    apply coordinate_survival
    rw [eq i]
    exact ind.ne_zero i
  intro empty g
  have hx : observed F S α g ∈ Submodule.span ℂ (Set.range v) :=
    span.symm ▸ (show observed F S α g ∈ survivingSpace F S α from
      Submodule.subset_span (Set.mem_range_self _))
  have none : Set.range v = ∅ := Set.eq_empty_of_forall_notMem (by
    rintro _ ⟨i,rfl⟩
    exact Nat.not_lt_zero _ (i.isLt.trans_le empty.le))
  rw [none,Submodule.span_empty,Submodule.mem_bot] at hx
  exact hx

/-- Count losses only inside the actually observed space. Duplicate
evaluations do not create a dimension and neither loss is charged twice. -/
def afterCusp := (EvSpace F).map (cuspKernel F).mkQ

theorem conservation :
    survivingRank F S α +
      Module.finrank ℂ (LinearMap.ker ((relations F S α N).mkQ.domRestrict (afterCusp F))) +
      Module.finrank ℂ (LinearMap.ker ((cuspKernel F).mkQ.domRestrict (EvSpace F))) =
      width F := by
  have first := LinearMap.finrank_range_add_finrank_ker
    ((cuspKernel F).mkQ.domRestrict (EvSpace F))
  have second := LinearMap.finrank_range_add_finrank_ker
    ((relations F S α N).mkQ.domRestrict (afterCusp F))
  have range₁ : LinearMap.range ((cuspKernel F).mkQ.domRestrict (EvSpace F)) =
      afterCusp F := by
    ext y
    constructor
    · rintro ⟨a,rfl⟩
      exact ⟨a.val,a.property,rfl⟩
    · rintro ⟨a,ha,rfl⟩
      exact ⟨⟨a,ha⟩,rfl⟩
  have range₂ : LinearMap.range ((relations F S α N).mkQ.domRestrict (afterCusp F)) =
      survivingSpace F S α := by
    have eq : survivingSpace F S α = (afterCusp F).map (relations F S α N).mkQ := by
      unfold afterCusp EvSpace survivingSpace
      rw [Submodule.map_span,← Set.range_comp,Submodule.map_span,← Set.range_comp]
      rfl
    rw [eq]
    ext y
    constructor
    · rintro ⟨a,rfl⟩
      exact ⟨a.val,a.property,rfl⟩
    · rintro ⟨a,ha,rfl⟩
      exact ⟨⟨a,ha⟩,rfl⟩
  rw [range₁] at first
  rw [range₂] at second
  unfold survivingRank
  rw [second]
  exact first

#print axioms conservation

#print axioms finite_choice
#print axioms extract_family
#print axioms coordinate_survival
#print axioms surviving_basis
end
end Foundations.NumberTheory.AbelianSurfaces.PointCounts.GLOrbitTransport

namespace PairExtractionAudit
open Lean Foundations.NumberTheory.AbelianSurfaces.PointCounts.GLOrbitTransport

private partial def collect (env : Environment) (n : Name) : StateM NameSet Unit := do
  if (← get).contains n then return
  modify (·.insert n)
  if let some decl := env.find? n then
    for child in decl.getUsedConstantsAsSet do
      if child.toString.contains "Foundations." then collect env child

set_option maxHeartbeats 5000000 in
run_cmd do
  let env ← getEnv
  for root in [``extract_family,``surviving_basis] do
    let names := ((collect env root).run {}).2.toList
    for target in [``Foundations.Logic.Survival.complete_survival,
        ``HeckeConstraint.indexed_row, ``HeckeConstraint.tileRow, ``swap_survival,
        ``equation, ``parabolic_zero] do
      unless names.contains target do throwError "Missing {target} from {root}"
    let hits := names.filter fun name =>
      ["Galois","Faltings","Asymptotics","UpperHalfPlane","ModularForm","RankTwoEigenform"].any
        fun key => name.toString.contains key
    unless hits.isEmpty do throwError "Unexpected inputs to {root}: {hits}"
    logInfo m!"{root} passed the pair extraction audit ({names.length} project declarations)."
end PairExtractionAudit
