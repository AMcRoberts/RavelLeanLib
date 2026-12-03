import Foundations.Substitutions.Model.PisotMassGap
import Foundations.Substitutions.Model.OffsetMotion

/-! The native velocity is not zero, so the native mass gap is positive.

The velocity vanishes exactly when no edge between unmatched overlaps changes the offset:
row by row, the sum of the Hamiltonian entries between different offsets is at most minus
the sum of the squares of the edge weights that change the offset. -/

namespace Foundations.Substitutions.Model.NativeMass

open PisotSpec PisotSpec.Subst PisotMassGap PairedOccurrenceEnumeration

variable {n : ℕ} {σ : Subst n} {β : ℝ} {ℓ : Fin n → ℝ}

section Row

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- One row: `p` has nonnegative entries of total at most one, and `b` is the row of `1 - P`. -/
theorem row_bound (p u : V → ℝ) (k : V) (p0 : ∀ i, 0 ≤ p i) (p1 : ∑ i, p i ≤ 1) :
    ∑ i, ∑ j, (if u i = u j then 0 else ((if k = i then 1 else 0) - p i)*((if k = j then 1 else 0) - p j)) ≤
      -∑ i, (if u i = u k then 0 else p i)^2 := by
  let x : V → ℝ := fun i => if u i = u k then (if k = i then 1 else 0) - p i else 0
  let y : V → ℝ := fun i => if u i = u k then 0 else p i
  have y0 (i : V) : 0 ≤ y i := by
    simp only [y]
    split_ifs
    · exact le_rfl
    · exact p0 i
  have term (i j : V) : (if u i = u j then 0 else ((if k = i then 1 else 0) - p i)*((if k = j then 1 else 0) - p j)) ≤
      -(x i*y j) - y i*x j + y i*y j - (if i = j then y i^2 else 0) := by
    by_cases hi : u i = u k <;> by_cases hj : u j = u k
    · have : u i = u j := hi.trans hj.symm
      simp [x,y,hi,hj]
    · have ij : u i ≠ u j := fun h => hj (h ▸ hi)
      have kj : k ≠ j := fun h => hj (h ▸ rfl)
      have ne : i ≠ j := fun h => ij (h ▸ rfl)
      simp only [x,y,if_neg ij,if_pos hi,if_neg hj,if_neg kj,if_neg ne]
      exact le_of_eq (by ring)
    · have ij : u i ≠ u j := fun h => hi (h.trans hj)
      have ki : k ≠ i := fun h => hi (h ▸ rfl)
      have ne : i ≠ j := fun h => ij (h ▸ rfl)
      simp only [x,y,if_neg ij,if_neg hi,if_pos hj,if_neg ki,if_neg ne]
      exact le_of_eq (by ring)
    · have ki : k ≠ i := fun h => hi (h ▸ rfl)
      have kj : k ≠ j := fun h => hj (h ▸ rfl)
      by_cases e : i = j
      · subst e
        simp [x,y,hi]
        nlinarith
      · by_cases ij : u i = u j
        · simp [x,y,hi,hj,ki,kj,e,ij]
          exact mul_nonneg (p0 i) (p0 j)
        · simp [x,y,hi,hj,ki,kj,e,ij]
  have total := Finset.sum_le_sum (s := Finset.univ) fun i _ => Finset.sum_le_sum (s := Finset.univ) fun j _ => term i j
  refine total.trans ?_
  have X : ∑ i, x i + ∑ i, -y i = 1 - ∑ i, p i := by
    rw [← Finset.sum_add_distrib]
    have : ∀ i, x i + -y i = (if k = i then 1 else 0) - p i := by
      intro i
      by_cases h : u i = u k
      · simp [x,y,h]
      · have : k ≠ i := fun e => h (e ▸ rfl)
        simp [x,y,h,this]
    rw [Finset.sum_congr rfl fun i _ => this i,Finset.sum_sub_distrib]
    simp
  rw [Finset.sum_neg_distrib] at X
  have Y0 : 0 ≤ ∑ i, y i := Finset.sum_nonneg fun i _ => y0 i
  have expand : ∑ i, ∑ j, (-(x i*y j) - y i*x j + y i*y j - (if i = j then y i^2 else 0)) =
      -((∑ i, x i)*∑ j, y j) - (∑ i, y i)*(∑ j, x j) + (∑ i, y i)*(∑ j, y j) - ∑ i, y i^2 := by
    simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_neg_distrib,Finset.sum_mul_sum]
    simp
  rw [expand]
  change _ ≤ -∑ i, y i^2
  nlinarith

end Row

section Packet

variable {Label V : Type*} [DecidableEq Label] [Fintype V] [DecidableEq V] (C : CompletePacket Label V ℝ)

/-- If the velocity vanishes, edges between unmatched overlaps keep the offset. -/
theorem edge_of_velocity_zero (zero : velocity C = 0) (k i : C.NC)
    (ne : separation (C.state i.val) ≠ separation (C.state k.val)) : C.neutralSurvival k i = 0 := by
  let u : C.NC → ℝ := fun i => separation (C.state i.val)
  let P := C.neutralSurvival
  have H (i j : C.NC) : (if u i = u j then 0 else C.neutralH i j) = 0 := by
    split_ifs with h
    · rfl
    · have := congrFun (congrFun zero i) j
      simp only [velocity,Matrix.zero_apply] at this
      exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr (Ne.symm h))
  have entry (i j : C.NC) : C.neutralH i j =
      ∑ k, ((if k = i then 1 else 0) - P k i)*((if k = j then 1 else 0) - P k j) := by
    simp only [CompletePacket.neutralH,neutralHamiltonian,Matrix.mul_apply,Matrix.transpose_apply,
      neutralBoundary,Matrix.sub_apply,Matrix.one_apply]
    rfl
  have sum : ∑ k, ∑ i, ∑ j, (if u i = u j then 0 else ((if k = i then 1 else 0) - P k i)*((if k = j then 1 else 0) - P k j)) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    refine Eq.trans ?_ (H i j)
    by_cases h : u i = u j
    · simp [h]
    · simp only [if_neg h]
      exact (entry i j).symm
  have rows : ∑ k, ∑ i, (if u i = u k then 0 else P k i)^2 ≤ 0 := by
    have b := Finset.sum_le_sum (s := Finset.univ) fun k (_ : k ∈ Finset.univ) =>
      row_bound (P k) u k (fun i => C.survival_nonnegative k i) (C.survival_substochastic k)
    rw [sum,Finset.sum_neg_distrib] at b
    linarith
  have nonneg (k : C.NC) : 0 ≤ ∑ i, (if u i = u k then 0 else P k i)^2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have z := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => nonneg k).mp (le_antisymm rows (Finset.sum_nonneg fun k _ => nonneg k)) k (Finset.mem_univ k)
  have zi := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).mp z i (Finset.mem_univ i)
  rw [if_neg ne] at zi
  exact pow_eq_zero_iff two_ne_zero |>.mp zi

/-- The velocity vanishes exactly when every edge between unmatched overlaps keeps the offset. -/
theorem velocity_zero_iff : velocity C = 0 ↔ ∀ k i : C.NC,
    separation (C.state i.val) ≠ separation (C.state k.val) → C.neutralSurvival k i = 0 := by
  refine ⟨edge_of_velocity_zero C,fun h => ?_⟩
  ext i j
  simp only [velocity,Matrix.zero_apply]
  by_cases e : separation (C.state j.val) = separation (C.state i.val)
  · rw [e,sub_self,mul_zero]
  · have ne : i ≠ j := fun h => e (h ▸ rfl)
    have : C.neutralH i j = 0 := by
      simp only [CompletePacket.neutralH,neutralHamiltonian,Matrix.mul_apply,Matrix.transpose_apply,
        neutralBoundary,Matrix.sub_apply,Matrix.one_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      change ((if k = i then 1 else 0) - C.neutralSurvival k i)*((if k = j then 1 else 0) - C.neutralSurvival k j) = 0
      by_cases ki : separation (C.state k.val) = separation (C.state i.val)
      · have kj : separation (C.state j.val) ≠ separation (C.state k.val) := fun h => e (h.trans ki)
        have : k ≠ j := fun h => kj (h ▸ rfl)
        rw [h k j kj,if_neg this]
        ring
      · have : k ≠ i := fun h => ki (h ▸ rfl)
        rw [h k i (Ne.symm ki),if_neg this]
        ring
    rw [this,zero_mul]

end Packet

section Pisot

variable (pisot : IsPisotPoly σ.mat.charpoly β) (det : σ.mat.det ≠ 0) (lengths : σ.LengthVec β ℓ)

theorem velocity_ne_zero (size : 2 ≤ n) : letI := nodeFintype pisot det lengths; letI := Classical.decEq (Node σ β ℓ)
    velocity (packet pisot det lengths) ≠ 0 := by
  let _ := nodeFintype pisot det lengths
  let _ := Classical.decEq (Node σ β ℓ)
  intro zero
  let C := packet pisot det lengths
  have hb := zero_lt_one.trans pisot.2.1
  have no (i : Node σ β ℓ) : C.coincidence i = false ↔ ¬ coincident i.1 := by
    rw [← coincidence_iff pisot det lengths i,Bool.not_eq_true]
  apply OffsetMotion.not_still size pisot (Resolution.rational_irreducible det pisot) det lengths
  intro o c ro no' child nc
  have rc := realOverlap_child_realized σ β hb ℓ lengths ro child
  by_contra ne
  let a : C.NC := ⟨⟨o,ro⟩,(no _).mpr no'⟩
  let b : C.NC := ⟨⟨c,rc⟩,(no _).mpr nc⟩
  obtain ⟨e,he,eq⟩ := mem_of_child child
  have hit : C.target a.val e.1 = b.val := C.state_injective ((C.child_normalises a.val e he).symm.trans eq)
  have positive : 0 < C.neutralSurvival a b := C.full_entry_positive_of_child a.val b.val ⟨e,he,hit⟩
  have z := edge_of_velocity_zero C zero a b (by
    change c.2.2 - 0 ≠ o.2.2 - 0
    rwa [sub_zero,sub_zero])
  exact positive.ne' z

/-- The native mass gap of every irreducible Pisot substitution on at least two letters is positive. -/
theorem massGap_pos (size : 2 ≤ n) : letI := nodeFintype pisot det lengths; letI := Classical.decEq (Node σ β ℓ)
    ∃ _ : Nonempty (packet pisot det lengths).NC, 0 < massGap (packet pisot det lengths) := by
  let _ := nodeFintype pisot det lengths
  let _ := Classical.decEq (Node σ β ℓ)
  have ne := nc_nonempty pisot det lengths size
  exact ⟨ne,(massGap_pos_iff _ (access pisot det lengths)).mpr (velocity_ne_zero pisot det lengths size)⟩

/-- The same, with the inflation factor and the tile lengths supplied by the substitution. -/
theorem irreduciblePisot_massGap (size : 2 ≤ n) (hσ : σ.IrredPisot) :
    ∃ (β : ℝ) (ℓ : Fin n → ℝ) (pisot : IsPisotPoly σ.mat.charpoly β) (det : σ.mat.det ≠ 0) (lengths : σ.LengthVec β ℓ),
      letI := nodeFintype pisot det lengths; letI := Classical.decEq (Node σ β ℓ)
      ∃ _ : Nonempty (packet pisot det lengths).NC, 0 < massGap (packet pisot det lengths) := by
  obtain ⟨det,β,pisot⟩ := hσ
  obtain ⟨ℓ,lengths⟩ := Resolution.exists_lengthVec det pisot
  exact ⟨β,ℓ,pisot,det,lengths,massGap_pos pisot det lengths size⟩

end Pisot

end Foundations.Substitutions.Model.NativeMass
