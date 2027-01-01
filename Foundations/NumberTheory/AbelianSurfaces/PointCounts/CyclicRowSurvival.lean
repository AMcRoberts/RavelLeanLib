import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicFrameSurvival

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

def state (α : P → Fin n → ℂ) (f : G → ℂ) (y : G) : ℂ × (Rows → ℂ) :=
  (f y,fun r => rowValue α f r y)

def carriers (S : Finset P) (α : P → Fin n → ℂ) (f : G → ℂ) (U : Finset A) :=
  state (S:=S) α f '' (insert 1 (frameOrbit U))

omit [NeZero n] in
theorem row_label (α : P → Fin n → ℂ) (f : G → ℂ) (r t : Rows) (h : label r = label t)
    (y : G) : rowValue α f r y = rowValue α f t y := by
  obtain ⟨p,hp,π,hπ,i,li,hi,g⟩ := r
  obtain ⟨q,hq,τ,hτ,j,lj,hj,z⟩ := t
  change (p,i) = (q,j) at h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
  simp only [rowValue,traceAt,exact_filter,rawWord_cons]
  rfl

theorem finite_states (hw : w ∈ S) (c : ℕ → Sites n) (ρ : Reader)
    (α : P → Fin n → ℂ) (U : Finset A) :
    (carriers S α (ρ.field fun m => stage w (c m)) U).Finite := by
  let f := ρ.field fun m => stage w (c m)
  obtain ⟨D,cover⟩ := digit_reps w n
  let R := insert (1:G) ((U ×ˢ D).image (fun z => framePoint z.1 z.2))
  apply (R.finite_toSet.image (state (S:=S) α f)).subset
  rintro _ ⟨y,hy,rfl⟩
  rcases Set.mem_insert_iff.mp hy with eq | h
  · subst y
    exact ⟨1,Finset.mem_insert_self _ _,rfl⟩
  obtain ⟨a,ha,t,ht,u,γ,rfl⟩ := h
  obtain ⟨v,hv,e⟩ := cover u
  refine ⟨framePoint a v,Finset.mem_insert_of_mem (Finset.mem_image.mpr
    ⟨(a,v),Finset.mem_product.mpr ⟨ha,hv⟩,rfl⟩),?_⟩
  have equal := read_frame w hw c ρ a u v e t ht γ
  have root : f (ratAdele n γ * framePoint (a * GeneralLinearGroup.scalar (Fin n) t) u) =
      f (framePoint a v) := equal []
  apply Eq.symm
  apply Prod.ext root
  funext r
  change rowValue α f r _ = rowValue α f r _
  simp only [rowValue,traceAt,exact_filter,root]
  exact congrArg (· - r.expected α * f (framePoint a v)) (equal [r])

section
variable (S : Finset LocalHecke.Prime) (α : LocalHecke.Prime → Fin n → ℂ)
    (f : GL (Fin n) 𝔸[ℚ] → ℂ) (U : Finset (GL (Fin n) ℝ))

def liveRows (m : ℕ) : Set ↥(carriers S α f U) :=
  {x | ∀ r : HeckeConstraint n S, rowLabels n S ⟨label r,r,rfl⟩ < m → x.val.2 r = 0}

omit [NeZero n] in
theorem shrink : Antitone (liveRows S α f U) :=
  fun _ _ le _ h r hr => h r (hr.trans_le le)

def restrictRow (m : ℕ) (x : ↥(liveRows S α f U (m+1))) : ↥(liveRows S α f U m) :=
  ⟨x.val,shrink S α f U (Nat.le_succ _) x.property⟩

omit [NeZero n] in
theorem all_rows_of_thread (b : Thread (L:=fun m => ↥(liveRows S α f U m))
    (restrictRow S α f U)) (m : ℕ) (r : HeckeConstraint n S) :
    (b.val m).val.val.2 r = 0 := by
  let k := rowLabels n S ⟨label r,r,rfl⟩
  have const (t : ℕ) : (b.val t).val = (b.val 0).val := by
    induction t with
    | zero => rfl
    | succ i ih => exact (congrArg Subtype.val (b.property i)).trans ih
  rw [const m,← const (k+1)]
  exact (b.val (k+1)).property r (Nat.lt_succ_self _)

end

theorem row_survival (hw : w ∈ S) (c : ℕ → Sites n) (ρ : Reader)
    (α : P → Fin n → ℂ) (U : Finset A)
    (one : ρ.field (fun m => stage w (c m)) 1 = 1)
    (profileRoot : ∀ ts : List Rows,
      rawWord ts (ρ.field fun m => stage w (c m)) 1 = profile α ts) :
    let f := ρ.field fun m => stage w (c m)
    CompleteSurvival.{0,0} (L:=fun m => ↥(liveRows S α f U m)) (restrictRow S α f U) ∧
    Nonempty (Thread (L:=fun m => ↥(liveRows S α f U m)) (restrictRow S α f U)) ∧
    ∃ k, ∀ m ≥ k, ∀ y ∈ insert 1 (frameOrbit U),
      (∀ q : Rows, rowLabels n S ⟨label q,q,rfl⟩ < m → rowValue α f q y = 0) →
      ∀ r : Rows, equation f α r y := by
  intro f
  let _ := (finite_states w hw c ρ α U).fintype
  have cs := (complete_survival.{0,0} (L:=fun m => ↥(liveRows S α f U m))
    (restrictRow S α f U)).1
  have at1 (r : Rows) : rowValue α f r 1 = 0 := by
    rw [rowValue,traceAt,exact_filter,show f 1 = 1 from one,mul_one,sub_eq_zero]
    exact (profileRoot [r]).trans (mul_one _)
  have occupied (m : ℕ) : Nonempty ↥(liveRows S α f U m) :=
    ⟨⟨⟨state α f 1,1,Set.mem_insert _ _,rfl⟩,fun r _ => at1 r⟩⟩
  obtain ⟨k,cut⟩ := Foundations.Logic.CapacityRank.stabilize _ (shrink S α f U)
  refine ⟨cs,cs.existence.mpr occupied,k,?_⟩
  intro m hm y hy zero r
  let point : ↥(carriers S α f U) := ⟨state α f y,y,hy,rfl⟩
  have live (l : ℕ) : point ∈ liveRows S α f U l := by
    apply shrink S α f U (le_max_left l m)
    rw [cut _ (hm.trans (le_max_right _ _)),← cut m hm]
    exact zero
  let b : Thread (L:=fun m => ↥(liveRows S α f U m)) (restrictRow S α f U) :=
    ⟨fun l => ⟨point,live l⟩,fun _ => rfl⟩
  have hit : rowValue α f r y = 0 := all_rows_of_thread S α f U b m r
  rw [rowValue,traceAt,exact_filter,sub_eq_zero] at hit
  exact (equation_of_read w hw c ρ r y α).mpr hit

#print axioms row_survival
end Individual
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut
