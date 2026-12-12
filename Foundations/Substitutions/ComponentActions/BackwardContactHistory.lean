import Foundations.Substitutions.ComponentActions.CoverFibreLocalComparison

/-! Inverse contact histories on genuine two-sided regular base orbits.
No covering-degree-one assumption is used. Inverses come from the proved
fibre bijections; contacts are not identified by arbitrary sheet numbers. -/
namespace Foundations.Substitutions.ComponentActions.CoverFibreTransport

open Foundations.Substitutions.Geometry Filter Topology

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {T B E Q : Type*} [NormedAddCommGroup T] [Fintype B]
  [DecidableEq B] [Fintype E] [AddCommGroup Q]
  [ProperSpace T] [MeasurableSpace T] [BorelSpace T] [Countable Q]
  (S : SelfReplicatingTiling T B E Q)

def backPoint (z : T) (n : ℕ) : T := S.Φ.symm^[n] z

def backShift (q : Q) (n : ℕ) : Q := S.A.symm^[n] q

theorem backShift_gamma (q : Q) (n : ℕ) :
    S.γ (backShift S q n)=backPoint S (S.γ q) n := by
  have inverse (u : Q) : S.γ (S.A.symm u)=S.Φ.symm (S.γ u) := by
    apply S.Φ.injective
    rw [← S.A_γ,S.A.apply_symm_apply,S.Φ.apply_symm_apply]
  induction n with
  | zero => rfl
  | succ n ih => simpa only [backShift,backPoint,Function.iterate_succ_apply'] using
      (inverse (backShift S q n)).trans (congrArg S.Φ.symm ih)

theorem backPoint_add (z w : T) (n : ℕ) :
    backPoint S (z+w) n=backPoint S z n+backPoint S w n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [backPoint] at ih ⊢
    simp only [Function.iterate_succ_apply']
    rw [ih,map_add]

theorem backPoint_add_gamma (z : T) (q : Q) (n : ℕ) :
    backPoint S (z+S.γ q) n=backPoint S z n+S.γ (backShift S q n) := by
  rw [backPoint_add,backShift_gamma]

theorem backShift_height (q : Q) (n : ℕ) :
    S.lam^n*S.v (backShift S q n)=S.v q := by
  have power (k : ℕ) (u : Q) : S.v (S.A^[k] u)=S.lam^k*S.v u := by
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply',S.A_v,ih,pow_succ']; ring
  have cancels : S.A^[n] (backShift S q n)=q :=
    Function.LeftInverse.iterate (fun u => S.A.apply_symm_apply u) n q
  rw [← power,cancels]

theorem inflate_backPoint_succ (z : T) (n : ℕ) :
    S.Φ (backPoint S z (n+1))=backPoint S z n := by
  simp [backPoint,Function.iterate_succ_apply']

def TwoSidedRegular (z : T) : Prop := ∀ n : ℕ, backPoint S z n∈regularOrbit S

theorem twoSidedRegular_isGδ : IsGδ {z | TwoSidedRegular S z} := by
  have equal : {z | TwoSidedRegular S z}=⋂ n : ℕ, (backPoint S · n) ⁻¹' regularOrbit S := by
    ext z
    simp [TwoSidedRegular]
  rw [equal]
  exact IsGδ.iInter fun n => (regularOrbit_isGδ S).preimage (S.Φ_cont'.iterate n)

theorem twoSidedRegular_dense : Dense {z | TwoSidedRegular S z} := by
  have gd (n : ℕ) : IsGδ ((backPoint S · n) ⁻¹' regularOrbit S) :=
    (regularOrbit_isGδ S).preimage (S.Φ_cont'.iterate n)
  have openMap (n : ℕ) : IsOpenMap (backPoint S · n) := by
    induction n with
    | zero => exact IsOpenMap.id
    | succ n ih =>
      change IsOpenMap (S.Φ.symm^[n+1])
      rw [Function.iterate_succ]
      exact ih.comp S.Φh.symm.isOpenMap
  have dense (n : ℕ) : Dense ((backPoint S · n) ⁻¹' regularOrbit S) :=
    (regularOrbit_dense S).preimage (openMap n)
  have equal : {z | TwoSidedRegular S z}=⋂ n : ℕ, (backPoint S · n) ⁻¹' regularOrbit S := by
    ext z
    simp [TwoSidedRegular]
  rw [equal]
  exact dense_iInter_of_Gδ gd dense

/-- Arithmetic exceptional points can be avoided simultaneously with
all forward/backward regularity conditions. Non-discreteness is derived
from the self-replicating geometric data, including in nonunit cases. -/
theorem twoSidedRegular_avoids_dense {I : Type*} [Countable I] (bad : I → T) :
    Dense {z | TwoSidedRegular S z ∧ ∀ i, z≠bad i} := by
  have dense_singleton (x : T) : Dense ({x}ᶜ : Set T) := by
    apply dense_compl_singleton_iff_not_open.mpr
    intro open_singleton
    obtain ⟨ε,positive,inside⟩ := Metric.isOpen_iff.mp open_singleton x (by simp)
    obtain ⟨d,nonzero,small⟩ := S.nondisc ε positive
    have member : x+d∈Metric.ball x ε := by
      rw [Metric.mem_ball,dist_eq_norm]
      simpa using small
    have equal : x+d=x := by simpa using inside member
    apply nonzero
    exact add_left_cancel (show x+d=x+0 by simpa using equal)
  have equality : {z | TwoSidedRegular S z ∧ ∀ i, z≠bad i}=
      {z | TwoSidedRegular S z} ∩ ⋂ i : I, ({bad i}ᶜ : Set T) := by
    ext z
    simp
  rw [equality]
  exact Dense.inter_of_Gδ (twoSidedRegular_isGδ S)
    (IsGδ.iInter_of_isOpen fun i => isClosed_singleton.isOpen_compl)
    (twoSidedRegular_dense S)
    (dense_iInter_of_isOpen (fun i => isClosed_singleton.isOpen_compl) (fun i => dense_singleton (bad i)))

theorem backward_preimage (z : T) (regular : TwoSidedRegular S z) (n : ℕ)
    (r : Fibre S (backPoint S z n)) :
    ∃ s : Q × B, s∈S.cov (backPoint S z (n+1)) ∧ S.pmap s=r.val := by
  have reg := regular (n+1)
  have target : r.val∈S.cov (S.Φ^[1] (backPoint S z (n+1))) := by
    simpa only [Function.iterate_one,inflate_backPoint_succ] using r.property
  obtain ⟨s,same⟩ := (fibreMap_bijective S (backPoint S z (n+1)) 1 reg.1
    (by simpa using reg.2 0) (reg.2 1)).2 ⟨r.val,target⟩
  exact ⟨s.val,s.property,by simpa [fibreMap] using congrArg Subtype.val same⟩

noncomputable def backwardContact (z : T) (regular : TwoSidedRegular S z)
    (r : Fibre S z) : (n : ℕ) → Fibre S (backPoint S z n)
  | 0 => r
  | n+1 =>
      ⟨Classical.choose (backward_preimage S z regular n (backwardContact z regular r n)),
        (Classical.choose_spec (backward_preimage S z regular n (backwardContact z regular r n))).1⟩

theorem backwardContact_step (z : T) (regular : TwoSidedRegular S z)
    (r : Fibre S z) (n : ℕ) :
    S.pmap (backwardContact S z regular r (n+1)).val=(backwardContact S z regular r n).val :=
  (Classical.choose_spec (backward_preimage S z regular n (backwardContact S z regular r n))).2

theorem backwardContact_projects (z : T) (regular : TwoSidedRegular S z)
    (r : Fibre S z) (n : ℕ) : S.pmap^[n] (backwardContact S z regular r n).val=r.val := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply,backwardContact_step,ih]

/-- The inverse history is UNIQUE contact by contact. Choice in its
definition cannot add branch memory or select a desired source outcome. -/
theorem backwardContact_unique (z : T) (regular : TwoSidedRegular S z)
    (r : Fibre S z) (n : ℕ) (s : Q × B)
    (present : s∈S.cov (backPoint S z n)) (projects : S.pmap^[n] s=r.val) :
    s=(backwardContact S z regular r n).val := by
  exact contact_iterate_injective S (backPoint S z n) (regular n).1 n
    present (backwardContact S z regular r n).property
    (projects.trans (backwardContact_projects S z regular r n).symm)

/-- No nonzero vector can lie in every sufficiently deep image of one
compact set. This follows from the actual uniform contraction field. -/
theorem contracting_compact_tail_zero (K : Set T) (compact : IsCompact K)
    (x : T) (N : ℕ) (present : ∀ n≥N, ∃ y∈K, x=S.Φ^[n] y) : x=0 := by
  by_contra nonzero
  have positive : 0<‖x‖ := norm_pos_iff.mpr nonzero
  obtain ⟨R,hR⟩ := (compact.image (S.Φ_cont.iterate N)).isBounded.exists_norm_le
  obtain ⟨k,hk⟩ := S.Φ_contract R ‖x‖ positive
  obtain ⟨y,hy,same⟩ := present (k+N) (by omega)
  have small := hk (S.Φ^[N] y) (hR _ ⟨y,hy,rfl⟩)
  rw [← Function.iterate_add_apply,← same] at small
  exact (lt_irrefl ‖x‖) small

end Foundations.Substitutions.ComponentActions.CoverFibreTransport
