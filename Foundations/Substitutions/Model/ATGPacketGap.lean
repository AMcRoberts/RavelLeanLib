import Foundations.Substitutions.Model.NeutralZeroGap
import Foundations.Substitutions.Model.PisotAbsorption

/-! The original Hamiltonian restricted to coincidence-accessible coordinates.
The full packet, including every closed class, retains its original spectrum. -/

namespace Foundations.Substitutions.Model.CompletePacket
open Matrix PairedOccurrenceEnumeration PisotMassGap
open Foundations.Substitutions.Dynamics.SurvivalMass
noncomputable section

variable {Label V : Type*} [DecidableEq Label] [Fintype V] [DecidableEq V]
  (C : CompletePacket Label V ℝ)

/-- Retain precisely the unmatched vertices that have a finite indexed exit. -/
def escaping : Finset C.NC := by
  classical
  exact Finset.univ.filter C.ReachesCoincidence

theorem mem_escaping (i : C.NC) : i ∈ C.escaping ↔ C.ReachesCoincidence i := by
  classical
  simp [escaping]

theorem escaping_row (i : C.NC) :
    ∑ j : ↥C.escaping, C.neutralSurvival i j.val ≤ ∑ j : C.NC, C.neutralSurvival i j := by
  refine (Finset.sum_attach C.escaping (fun j => C.neutralSurvival i j)).le.trans ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ =>
    C.survival_nonnegative i j

/-- The inherited weights, without renormalizing any surviving row. -/
def escapingKernel : Kernel (↥C.escaping) Unit (↥C.escaping) where
  target _ _ j := j
  weight i _ j := C.neutralSurvival i.val j.val
  nonneg i _ j := C.survival_nonnegative i.val j.val
  row_le i _ := (C.escaping_row i.val).trans (C.survival_substochastic i.val)

theorem escaping_reaches [Nonempty (↥C.escaping)] (i : ↥C.escaping) :
    ReachesAbsorption C.escapingKernel () i := by
  have aux (u : C.NC) (path : C.ReachesCoincidence u) :
      ReachesAbsorption C.escapingKernel () ⟨u,(C.mem_escaping _).mpr path⟩ := by
    induction path with
    | exit u e member coin =>
      let j : C.Coin := ⟨C.target u.val e.1,by simp [coin]⟩
      have positive := C.full_entry_positive_of_child u.val j.val ⟨e,member,rfl⟩
      have loss : 0 < C.absorptionFraction u := positive.trans_le
        (Finset.single_le_sum (fun k _ => C.full_entry_nonnegative u.val k.val) (Finset.mem_univ j))
      have row := C.survival_absorption_row u
      apply ReachesAbsorption.atLoss
      exact (C.escaping_row u).trans_lt (by linarith)
    | step u v e member target later ih =>
      let v' : ↥C.escaping := ⟨v,(C.mem_escaping _).mpr later⟩
      have positive : 0 < C.neutralSurvival u v := by
        apply C.full_entry_positive_of_child u.val v.val
        exact ⟨e,member,target⟩
      exact ReachesAbsorption.previous _ v' v' positive rfl ih
  exact aux i.val ((C.mem_escaping _).mp i.property)

/-- Principal submatrix of the original neutral Hamiltonian. -/
def escapingH : Matrix (↥C.escaping) (↥C.escaping) ℝ :=
  C.neutralH.submatrix Subtype.val Subtype.val

theorem escaping_positive : C.escapingH.PosDef := by
  classical
  let B := (1-C.neutralSurvival).submatrix id (fun i : ↥C.escaping => i.val)
  have gram : C.escapingH = Bᴴ * B := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    rfl
  rw [gram]
  apply Matrix.PosDef.conjTranspose_mul_self
  intro x y same
  cases isEmpty_or_nonempty (↥C.escaping) with
  | inl empty => exact Subsingleton.elim _ _
  | inr nonempty =>
    have bij := boundary_invertible_of_reachable C.escapingKernel () C.escaping_reaches
    apply bij.1
    have eq (f : ↥C.escaping → ℝ) (i : ↥C.escaping) :
        ((1 - kernelLinearTransfer C.escapingKernel ()) f) i = (B *ᵥ f) i.val := by
      change f i - ∑ j : ↥C.escaping, C.neutralSurvival i.val j.val * f j = _
      simp only [B,Matrix.mulVec,dotProduct,Matrix.submatrix_apply,id_eq,Matrix.sub_apply,
        Matrix.one_apply,sub_mul,Finset.sum_sub_distrib,Subtype.val_inj]
      simp
    funext i
    rw [eq,eq,same]

/-- Exact bottom eigenvalue on the coordinates admitting a path to coincidence. -/
def escapingEnergy [Nonempty (↥C.escaping)] : ℝ :=
  leastEigenvalue C.escapingH C.escaping_positive.isHermitian

theorem escapingEnergy_pos [Nonempty (↥C.escaping)] : 0 < C.escapingEnergy :=
  (leastEigenvalue_pos_iff _ _).mpr C.escaping_positive

/-- Failure to escape is exact conservation at every level of this node,
not just an extremal statement about the collection of all nodes. -/
theorem outside_iff_full (i : C.NC) :
    i ∉ C.escaping ↔ ∀ m, C.ncKernel.survival () m i = 1 := by
  let _ : Nonempty C.NC := ⟨i⟩
  rw [mem_escaping]
  have eq (j : C.NC) : C.ReachesCoincidence j ↔ ReachesAbsorption C.ncKernel () j :=
    ⟨C.reachesCoincidence_reachesAbsorption j, C.reachesAbsorption_reachesCoincidence j⟩
  rw [eq]
  constructor
  · intro h m
    induction m generalizing i with
    | zero => rfl
    | succ m ih =>
      rw [Kernel.survival,Kernel.transfer]
      have full : (∑ j, C.ncKernel.weight i () j) = 1 :=
        le_antisymm (C.ncKernel.row_le i ()) (le_of_not_gt fun loss => h (.atLoss i loss))
      refine Eq.trans ?_ full
      refine Finset.sum_congr rfl fun j _ => ?_
      rcases (C.ncKernel.nonneg i () j).eq_or_lt with z | pos
      · rw [← z,zero_mul]
      · rw [ih _ (fun later => h (.previous i _ j pos rfl later)),mul_one]
  · intro full path
    obtain ⟨m,lt⟩ := reaches_absorption_has_loss C.ncKernel () i path
    exact lt.ne (full m)

theorem closed_budget (h : C.HasClosedNCClass) :
    HasClosedClass C.ncKernel () ∧ PisotSpec.SourceMassBudget.verdict C.ncKernel = 1 ∧
      ∀ m, PisotSpec.SourceMassBudget.surviving C.ncKernel m = 1 := by
  obtain ⟨i,hi⟩ := not_forall.mp (C.closed_nc_iff_not_all_reach.mp h)
  let _ : Nonempty C.NC := ⟨i⟩
  have cl := (closed_class_iff_not_all_reachable C.ncKernel ()).mpr
    (fun all => hi (C.reachesAbsorption_reachesCoincidence _ (all i)))
  exact ⟨cl,if_pos cl,PisotSpec.SourceMassBudget.surviving_of_closed C.ncKernel cl⟩

/-- The first positive eigenvalue is taken from the original Hamiltonian.
The statement contains its attainment as well as its exact order property. -/
theorem first_excitation (nz : C.neutralH ≠ 0) :
    ∃ E : ℝ, 0 < E ∧ E ∈ spectrum ℝ C.neutralH ∧
      ∀ ev : ℝ, ev ∈ spectrum ℝ C.neutralH → 0 < ev → E ≤ ev := by
  classical
  have psd : C.neutralH.PosSemidef :=
    neutral_positive_semidefinite C.system.beta (fun i : C.NC => C.mass i.val) C.ncCountMatrix
  let f := psd.isHermitian.eigenvalues
  let I := Finset.univ.filter (fun i => 0 < f i)
  have ne : I.Nonempty := by
    by_contra h
    apply nz
    apply psd.isHermitian.eigenvalues_eq_zero_iff.mp
    funext i
    exact le_antisymm (le_of_not_gt (fun gt =>
      h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,gt⟩⟩)) (psd.eigenvalues_nonneg i)
  obtain ⟨i,hi,low⟩ := Finset.exists_min_image I f ne
  refine ⟨f i,(Finset.mem_filter.mp hi).2,psd.isHermitian.eigenvalues_mem_spectrum_real i,?_⟩
  intro x hx pos
  rw [psd.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨j,rfl⟩ := hx
  exact low _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j,pos⟩)

variable [Nonempty C.NC]

/-- No velocity rescaling is used to manufacture a positive ground energy.
When the velocity is nonzero, there is a first strictly positive mass even
if the ground energy itself vanishes. -/
theorem first_positive_mass (moving : velocity C ≠ 0) :
    ∃ m : ℝ, 0 < m ∧ m * speedSquared C ∈ spectrum ℝ C.neutralH ∧
      (∀ x : ℝ, x * speedSquared C ∈ spectrum ℝ C.neutralH → 0 < x → m ≤ x) ∧
      (0 < C.neutralGroundEnergy → m = massGap C) := by
  have c := (speedSquared_pos_iff C).mpr moving
  have nz : C.neutralH ≠ 0 := fun e => moving (by ext i j; simp [velocity,e])
  obtain ⟨E,positive,mem,lowest⟩ := C.first_excitation nz
  refine ⟨E / speedSquared C,div_pos positive c,by rw [div_mul_cancel₀ _ c.ne'];exact mem,
    fun x hx px => (div_le_iff₀ c).mpr (lowest _ hx (mul_pos px c)),?_⟩
  intro ground
  have psd : C.neutralH.PosSemidef :=
    neutral_positive_semidefinite C.system.beta (fun i : C.NC => C.mass i.val) C.ncCountMatrix
  have same : E = C.neutralGroundEnergy := by
    obtain ⟨i,_,lo⟩ := Finset.exists_min_image Finset.univ psd.isHermitian.eigenvalues Finset.univ_nonempty
    have attain : C.neutralGroundEnergy = psd.isHermitian.eigenvalues i := le_antisymm
      (Finset.inf'_le _ (Finset.mem_univ i)) (Finset.le_inf' Finset.univ_nonempty _ lo)
    refine le_antisymm (lowest _ (attain.symm ▸ psd.isHermitian.eigenvalues_mem_spectrum_real i) ground) ?_
    rw [psd.isHermitian.spectrum_real_eq_range_eigenvalues] at mem
    obtain ⟨j,rfl⟩ := mem
    rw [attain]
    exact lo j (Finset.mem_univ _)
  rw [same,massGap]
end
end Foundations.Substitutions.Model.CompletePacket
