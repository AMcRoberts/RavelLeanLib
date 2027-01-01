import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicClearing

namespace Foundations.NumberTheory.AbelianSurfaces.CyclicCut
open LocalHecke Matrix PointCounts.GlobalGLn PointCounts.GLOrbitTransport
open Foundations.Logic.Survival NumberField RamanujanBound.Statement
open scoped Classical NumberField.AdeleRing
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {n : ℕ} [NeZero n] (w : LocalHecke.Prime) {S : Finset LocalHecke.Prime}
local notation "G" => GL (Fin n) 𝔸[ℚ]
local notation "Rows" => HeckeConstraint n S

def node (rs : List Rows) : sourceOrbit (n:=n) w S :=
  ⟨word rs (source w n),Submodule.subset_span ⟨rs,rfl⟩⟩

def admitted (m : ℕ) : List Rows → Prop
  | [] => True
  | r :: rs => node w (r::rs) ∈ windowTests n w S m ∧ admitted m rs

theorem node_in {m : ℕ} (rs : List Rows) (h : admitted w m rs) :
    node w rs ∈ windowTests n w S m := by
  cases rs with
  | nil => exact starts (start w S) (action w) (coding n w S) m
  | cons r rs => exact h.1

theorem retained {m k : ℕ} (le : m ≤ k) (rs : List Rows) :
    admitted w m rs → admitted w k rs := by
  induction rs with
  | nil => exact fun _ => trivial
  | cons r rs ih =>
    intro h
    exact ⟨tests_mono _ _ _ le h.1,ih h.2⟩

theorem reaches (rs : List Rows) : ∃ m, admitted w m rs := by
  induction rs with
  | nil => exact ⟨0,trivial⟩
  | cons r rs ih =>
    obtain ⟨m,hm⟩ := ih
    obtain ⟨k,hk⟩ := append_test _ _ _ r _ m (node_in w rs hm)
    exact ⟨max k m,tests_mono _ _ _ (le_max_left k m) hk,retained w (le_max_right k m) rs hm⟩

omit [NeZero n] in
theorem homogeneous_word (φ : space n) (hu : ∀ p ∉ S, IsUnramified p φ.val)
    (rs : List Rows) (p : LocalHecke.Prime) (hp : p ∉ S) :
    IsUnramified p (word rs φ).val := by
  induction rs with
  | nil => exact hu p hp
  | cons r rs ih => exact compact_transport r p _ ih

theorem blend_word (hw : w ∈ S) (c : Sites n) (rs : List Rows) :
    word rs (blend w c (source w n)) = blend w c (node w rs).val := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [word,LinearMap.comp_apply,ih,blend_sheets w hw]
    rfl

variable (α : LocalHecke.Prime → Fin n → ℂ)

def profile (rs : List Rows) : ℂ := (rs.map (HeckeConstraint.expected α)).prod

structure Realizes (m : ℕ) (φ : space n) : Prop where
  cusp : IsCuspForm φ.val
  norm : φ.val 1 = 1
  good : ∀ p ∉ S, IsUnramified p φ.val
  centre : ∀ p g, φ.val (g * centralStep n p) = φ.val g
  step : ∀ (r : HeckeConstraint n S) rs, admitted w m (r::rs) →
    (word (r::rs) φ).val 1 = r.expected α * (word rs φ).val 1

abbrev WordLevel (S : Finset LocalHecke.Prime) (m : ℕ) :=
  {f : {rs : List (HeckeConstraint n S) // admitted w m rs} → ℂ //
    ∃ φ : space n, Realizes w (S:=S) α m φ ∧ ∀ rs, f rs = (word rs.val φ).val 1}

theorem exact_word {m : ℕ} {φ : space n} (h : Realizes w (S:=S) α m φ)
    (rs : List Rows) (hr : admitted w m rs) :
    (word rs φ).val 1 = profile α rs := by
  induction rs with
  | nil => exact h.norm
  | cons r rs ih =>
    rw [h.step r rs hr,ih hr.2]
    rfl

theorem unique_level (m : ℕ) (a b : WordLevel w α S m) : a = b := by
  obtain ⟨φ,hφ,eφ⟩ := a.property
  obtain ⟨ψ,hψ,eψ⟩ := b.property
  apply Subtype.ext
  funext rs
  rw [eφ,eψ,exact_word w α hφ _ rs.property,exact_word w α hψ _ rs.property]

def restrictWord (S : Finset LocalHecke.Prime) (m : ℕ) (x : WordLevel w α S (m+1)) :
    WordLevel w α S m := by
  refine ⟨fun rs => x.val ⟨rs.val,retained w (Nat.le_succ m) _ rs.property⟩,?_⟩
  obtain ⟨φ,h,e⟩ := x.property
  exact ⟨φ,⟨h.cusp,h.norm,h.good,h.centre,fun r rs hr =>
    h.step r rs (retained w (Nat.le_succ m) _ hr)⟩,fun rs => e _⟩

theorem primal_survival (hw : w ∈ S) :
    ∃ β : LocalHecke.Prime → Fin n → ℂ,
      (∀ r : HeckeConstraint n S, r.j = n → r.expected β = 1) ∧
      CompleteSurvival.{0,0} (L:=WordLevel w β S) (restrictWord w β S) ∧
      ∃! b : Thread (L:=WordLevel w β S) (restrictWord w β S),
        ∀ m rs, (b.val m).val rs = profile β rs.val := by
  obtain ⟨β,L,nz,one,law,_,t,ht,_⟩ := sampling_survival (n:=n) w hw
  let _ : ∀ m, Subsingleton (WordLevel w β S m) := fun m => ⟨unique_level w β m⟩
  have live (m : ℕ) : Nonempty (WordLevel w β S m) := by
    obtain ⟨_,⟨c,rfl⟩,eq,_,_⟩ := (t.val m).property
    let φ := blend w c (source w n)
    have at_word (rs : List Rows) (hr : admitted w m rs) :
        (word rs φ).val 1 = L (node w rs) := by
      let i : ↥(windowTests n w S m) := ⟨_,node_in w rs hr⟩
      unfold φ
      rw [blend_word w hw,blend_one w hw c (node w rs),probe_eq w c (node w rs)]
      exact (eq i).symm.trans (ht m i)
    have norm : φ.val 1 = 1 := (at_word [] trivial).trans one
    refine ⟨⟨fun rs => (word rs.val φ).val 1,φ,
      ⟨?_,norm,blend_unramified w hw c,blend_global w c,?_⟩,fun _ => rfl⟩⟩
    · obtain ⟨cont,bd,left,z⟩ := φ.property
      exact ⟨fun h => one_ne_zero (norm.symm.trans (congrFun h 1)),cont,bd,left,z⟩
    intro r rs hr
    rw [at_word _ hr,at_word rs hr.2]
    exact law r (node w rs)
  have cs := (complete_survival.{0,0} (L:=WordLevel w β S) (restrictWord w β S)).1
  obtain ⟨b⟩ := cs.existence.mpr live
  refine ⟨β,nz,cs,b,fun m rs => ?_,fun a _ => ?_⟩
  · obtain ⟨φ,hφ,eφ⟩ := (b.val m).property
    exact (eφ rs).trans (exact_word w β hφ _ rs.property)
  exact Subtype.ext (funext fun m => unique_level w β m _ _)

omit [NeZero n] in
theorem cleared_word (g : G) (φ : space n) (good : ∀ p ∉ S, IsUnramified p φ.val)
    (rs : List Rows) :
    word rs (transport (cleared g)⁻¹ φ) = transport (cleared g)⁻¹ (word rs φ) := by
  have inv : PointCounts.GlobalGLn.Challenge.finite n (cleared g)⁻¹ ∈ integralLevelGL n := by
    rw [map_inv]
    apply (integralLevelGL n).inv_mem
    unfold cleared
    rw [map_mul,finite_ratAdele]
    exact intFactor_spec _
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rw [word,LinearMap.comp_apply,LinearMap.comp_apply,ih]
    exact (integral_shift _ inv _ _ (homogeneous_word φ good rs r.p r.hp)).2 r rfl

def WordData (S : Finset LocalHecke.Prime) (f : List (HeckeConstraint n S) → ℂ) : Prop :=
  f [] = 1 ∧ (∀ r rs, f (r::rs) = r.expected α * f rs) ∧
    (∀ r rs, f (rs ++ [r]) = r.expected α * f rs) ∧
    ∀ F : Finset (List (HeckeConstraint n S)), ∀ g : G,
      ∃ φ : space n, IsCuspForm φ.val ∧ φ.val g = 1 ∧
        (∀ p ∉ S, IsUnramified p φ.val) ∧
        ∀ γ : GL (Fin n) ℚ, ∀ u : goodMoves n S,
          let z := ratAdele n γ * g * u.val
          (∀ rs ∈ F, (word rs φ).val z = f rs) ∧
          ∀ (r : HeckeConstraint n S) rs, r::rs ∈ F →
            ∑ᶠ y ∈ MulAction.orbit (maximalCompact n r.p)
              (QuotientGroup.mk (heckeMatrix r.ϖ r.j) : LocalGL r.p n ⧸ maximalCompact n r.p),
              (word rs φ).val (z * matrixAt r.p y.out) = r.expected α * (word rs φ).val z

theorem simultaneous_words (hw : w ∈ S) :
    ∃ β : LocalHecke.Prime → Fin n → ℂ, ∃! f, WordData β S f := by
  obtain ⟨β,_,_,b,hb,_⟩ := primal_survival (n:=n) w hw
  refine ⟨β,profile β,⟨rfl,fun r rs => rfl,?_,?_⟩,?_⟩
  · intro r rs
    simp only [profile,List.map_append,List.prod_append,List.map_cons,List.map_nil,
      List.prod_cons,List.prod_nil,mul_one]
    exact mul_comm _ _
  · intro F g
    choose index valid using fun rs : List Rows => reaches w rs
    let m := F.sup index
    have cover (rs : List Rows) (h : rs ∈ F) : admitted w m rs :=
      retained w (Finset.le_sup h) rs (valid rs)
    obtain ⟨φ,laws,read⟩ := (b.val m).property
    let ψ := transport (cleared g)⁻¹ φ
    have norm : ψ.val g = 1 := (base_value g φ).trans laws.norm
    have good (p : LocalHecke.Prime) (hp : p ∉ S) : IsUnramified p ψ.val := by
      have inv : PointCounts.GlobalGLn.Challenge.finite n (cleared g)⁻¹ ∈ integralLevelGL n := by
        rw [map_inv]
        apply (integralLevelGL n).inv_mem
        unfold cleared
        rw [map_mul,finite_ratAdele]
        exact intFactor_spec _
      exact (integral_shift (S:=S) _ inv p φ (laws.good p hp)).1
    refine ⟨ψ,?_,norm,good,fun γ u => ?_⟩
    · obtain ⟨cont,bd,left,z⟩ := ψ.property
      exact ⟨fun h => one_ne_zero (norm.symm.trans (congrFun h g)),cont,bd,left,z⟩
    let z := ratAdele n γ * g * u.val
    have eval (rs : List Rows) (h : admitted w m rs) :
        (word rs ψ).val z = profile β rs := by
      have hr := read ⟨rs,h⟩
      have ht := hb m ⟨rs,h⟩
      unfold z
      rw [same_value _ (homogeneous_word ψ good rs)]
      unfold ψ
      rw [cleared_word g φ laws.good,base_value]
      exact hr.symm.trans ht
    refine ⟨fun rs h => eval rs (cover rs h),?_⟩
    intro r rs h
    have ok := cover _ h
    rw [as_sum r _ (homogeneous_word ψ good rs r.p r.hp)]
    exact (eval (r::rs) ok).trans (congrArg (r.expected β * ·) (eval rs ok.2).symm)
  intro f h
  funext rs
  induction rs with
  | nil => exact h.1
  | cons r rs ih => exact (h.2.1 r rs).trans (congrArg (r.expected β * ·) ih)

#print axioms primal_survival
#print axioms simultaneous_words
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut
