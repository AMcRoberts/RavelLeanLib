import Foundations.Substitutions.Bell.ExchangeGate
import Foundations.Substitutions.Evolution.AncestryMemory

namespace Foundations.Substitutions.Bell.FaceRace
open Foundations.Substitutions.Evolution CausalSectors BoundaryClock AncestryMemory
open PisotSpec PisotSpec.Subst PisotSpec.NonunitReturnSeparation Matrix
noncomputable section
open scoped Classical

variable {n : ℕ} {σ : Subst n} {β : ℝ} {u : Fin n → ℝ}

/-- The mark is measured at the receiving end of a fixed face.
The last edge disappears in the difference of the two runs. -/
def change (S : Finset (Addr n)) (A : Set (Addr n)) (u : Fin n → ℝ)
    (x : Addr n) (j : Fin n) :=
  mark S u x j - mark (recut S A) u x j

theorem cone_change (det : σ.mat.det ≠ 0) (p : IsPisotPoly σ.mat.charpoly β)
    (cost : σ.LengthVec β u) (pos : ∀ i, 0 < u i)
    (k j : Fin n) (short : ∀ i, u k ≤ u i)
    (a b z x : Addr n) (step : a + Pi.single k 1 ≤ x) (xz : x ≤ z)
    (other : ¬ b ≤ x) (distinct : a ≠ b) (A : Set (Addr n)) :
    change (twoCones a b z) A u x j = if a ∈ A then Pi.single k 1 else 0 := by
  have ax := (edge_lt (show Edge a (a + Pi.single k 1) from ⟨k,rfl⟩)).trans_le step
  have am : a ∈ twoCones a b z := Finset.mem_union.mpr
    (.inl (Finset.mem_Icc.mpr ⟨le_rfl,ax.le.trans xz⟩))
  have xm : x ∈ twoCones a b z := Finset.mem_union.mpr
    (.inl (Finset.mem_Icc.mpr ⟨ax.le,xz⟩))
  have xr : x ∈ recut (twoCones a b z) A :=
    mem_recut.mpr ⟨xm,.inl (fun h => h.2 _ am ax)⟩
  apply RefinementClock.time_injective det p cost
  rw [change,mark,mark,if_pos xm,if_pos xr,add_sub_add_right_eq_sub,
      difference,history_date u xm,history_date u xr]
  have e := cone_joint pos k short a b z x step xz other distinct A
  dsimp only at e
  rw [e]
  split <;> simp [observedLength,Pi.single_apply]

theorem phase_compare {G : Type*} (code : Addr n → G) (δ : Addr n)
    (s t : Bool) (visible : code δ ≠ code 0) :
    (code (if s then δ else 0) = code (if t then δ else 0)) ↔ s = t := by
  cases s <;> cases t <;> simp [visible,Ne.symm visible]

theorem resolving_depth (deep : NoDivisible σ.mat) (v : Addr n) (nv : v ≠ 0) :
    ∃ k, phase σ k v ≠ phase σ k 0 := by
  obtain ⟨k,sep⟩ := finite_envelope_alignment σ.mat deep {v}
  refine ⟨k,fun h => nv ?_⟩
  rw [phase,phase,QuotientAddGroup.eq_iff_sub_mem,sub_zero] at h
  exact (sep v (by simp)).mp h

/-- The unnormalised agreement selector follows the active channel at
every resolving digit. Its score is algebraic maximum. -/
theorem hard_selector : gateScore 1 = 4 := by rw [duty_score]; norm_num

/-- The conditional correlation table acts on two response channels. -/
def transfer (p a b : ℝ) :=
  (gateCorr p false false * a + gateCorr p false true * b,
   gateCorr p true false * a + gateCorr p true true * b)

theorem transfer_twice (p a b : ℝ) :
    let v := transfer p a b
    transfer p v.1 v.2 = (2*p^2*a, 2*p^2*b) := by
  simp [transfer,gate_corr,spin]
  constructor <;> ring

theorem reciprocal_iff (p : ℝ) (hp : 0 ≤ p) :
    (∀ a b, let v := transfer p a b
            transfer p v.1 v.2 = (a,b)) ↔ gateScore p = 2*Real.sqrt 2 := by
  have sq := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have nn := Real.sqrt_nonneg (2:ℝ)
  rw [duty_score]
  constructor
  · intro h
    have e := (transfer_twice p 1 0).symm.trans (h 1 0)
    have h1 := congrArg Prod.fst e
    simp only [mul_one] at h1
    nlinarith
  · intro h a b
    have eq : 2*p^2=1 := by nlinarith [congrArg (fun x : ℝ => x^2) h]
    simpa only [eq,one_mul] using transfer_twice p a b


/-- A macroscopic displacement can vanish at arbitrary incidence depth. -/
theorem determinant_depth (σ : Subst n) (k : ℕ) (x y v : Addr n)
    (eq : x-y = σ.mat.det^k • v) : phase σ k x = phase σ k y := by
  rw [phase,phase,QuotientAddGroup.eq_iff_sub_mem,eq]
  refine ⟨(σ.mat^k).adjugate *ᵥ v,?_⟩
  change (σ.mat^k) *ᵥ ((σ.mat^k).adjugate *ᵥ v) = _
  rw [mulVec_mulVec, Matrix.mul_adjugate, Matrix.det_pow, smul_mulVec, one_mulVec]

/-- At any depth, moving both arms of the read head by the same
tail changes neither the raw relative mark nor the calibration. -/
theorem tail_invariant (σ : Subst n) (k : ℕ) (x y tail : Addr n) :
    phase σ k ((x+tail)-(y+tail)) = phase σ k (x-y) := by
  rw [add_sub_add_right_eq_sub]

/-- The same two marks on separate branches agree whenever the branch
displacement is hidden at this depth. -/
theorem branch_agreement (σ : Subst n) (k : ℕ) (x l r : Addr n) :
    phase σ k (x+l) = phase σ k (x+r) ↔ phase σ k l = phase σ k r := by
  rw [phase,phase,phase,phase,QuotientAddGroup.eq_iff_sub_mem,
    QuotientAddGroup.eq_iff_sub_mem,add_sub_add_left_eq_sub]

/-- Conditioning one fair pair of binary signals on agreement and
disagreement produces this two-channel gain. The mean square condition
is extra structure, not a consequence of the observation of a digit. -/
theorem transfer_energy (p a b : ℝ) :
    (transfer p a b).1^2 + (transfer p a b).2^2 = 2*p^2*(a^2+b^2) := by
  simp [transfer,gate_corr,spin]
  ring

theorem reciprocal_gain (p : ℝ) (hp : 0 ≤ p) :
    (∀ a b, (transfer p a b).1^2 + (transfer p a b).2^2 = a^2+b^2) ↔
    gateScore p = 2*Real.sqrt 2 := by
  rw [← reciprocal_iff p hp]
  constructor
  · intro h a b
    have e := h 1 0
    rw [transfer_energy] at e
    norm_num at e
    simpa only [e,one_mul] using transfer_twice p a b
  · intro h a b
    have e := (transfer_twice p 1 0).symm.trans (h 1 0)
    have h1 := congrArg Prod.fst e
    simp only [mul_one] at h1
    rw [transfer_energy,h1,one_mul]


/-- A single finite incidence resolution suffices for all preparations
of the two-cone device. The two inputs are measured mark changes. -/
theorem local_exchange_digit (det : σ.mat.det ≠ 0) (p : IsPisotPoly σ.mat.charpoly β)
    (cost : σ.LengthVec β u) (pos : ∀ i, 0 < u i)
    (nonunit : 1 < |σ.mat.det|) (k : Fin n) (short : ∀ i, u k ≤ u i) :
    ∃ m, ∀ (a b z x y : Addr n) (j l : Fin n), a ≠ b →
      a + Pi.single k 1 ≤ x → x ≤ z → ¬ b ≤ x →
      b + Pi.single k 1 ≤ y → y ≤ z → ¬ a ≤ y →
      ∀ A : Set (Addr n),
        (phase σ m (change (twoCones a b z) A u x j) =
         phase σ m (change (twoCones a b z) A u y l)) ↔ (a ∈ A ↔ b ∈ A) := by
  have irr : Irreducible ((σ.mat.map (Int.castRingHom ℚ)).charpoly) := by
    rw [Matrix.charpoly_map]; exact PisotSpec.charpoly_irreducible_of_det p det
  have nz : (Pi.single k 1 : Addr n) ≠ 0 := by
    intro h
    have e := congrFun h k
    simp at e
  obtain ⟨m,vis⟩ := resolving_depth (noDivisible_of_irreducible σ.mat irr nonunit) _ nz
  refine ⟨m,?_⟩
  intro a b z x y j l ne ax xz bx by' yz ay A
  have hx := cone_change det p cost pos k j short a b z x ax xz bx ne A
  have hy := cone_change det p cost pos k l short b a z y by' yz ay ne.symm A
  rw [show twoCones b a z = twoCones a b z from Finset.union_comm _ _] at hy
  rw [hx,hy]
  by_cases s : a ∈ A <;> by_cases t : b ∈ A <;> simp [s,t,vis,Ne.symm vis]

/-- In the two-cone experiment the source decision is read from the
transported differences. At one common resolving depth and every finer
depth, a joint future of the marks is equivalent to agreement of the
source decisions. The same recut and the same two marks work throughout.
The read head may move by any common tail. -/
theorem exchange_history (det : σ.mat.det ≠ 0) (p : IsPisotPoly σ.mat.charpoly β)
    (cost : σ.LengthVec β u) (nonunit : 1 < |σ.mat.det|)
    (k : Fin n) (short : ∀ i, u k ≤ u i) :
    ∃ m, ∀ (a b z x y : Addr n) (j l : Fin n), a ≠ b →
      a + Pi.single k 1 ≤ x → x ≤ z → ¬ b ≤ x →
      b + Pi.single k 1 ≤ y → y ≤ z → ¬ a ≤ y →
      ∀ A : Set (Addr n),
        let left := change (twoCones a b z) A u x j
        let right := change (twoCones a b z) A u y l
        ∀ d ≥ m, ∀ tail : Addr n,
          (∃ w r s, Path σ d (tail + left) r w ∧ Path σ d (tail + right) s w) ↔
            (a ∈ A ↔ b ∈ A) := by
  obtain ⟨m,resolve⟩ := local_exchange_digit det p cost cost.1 nonunit k short
  refine ⟨m,?_⟩
  intro a b z x y j l ne ax xz bx by' yz ay A left right d md tail
  rw [common_future,branch_agreement]
  constructor
  · intro same
    apply (resolve a b z x y j l ne ax xz bx by' yz ay A).mp
    change phase σ m left = phase σ m right
    induction md with
    | refl => exact same
    | step h ih => exact ih (phase_nested σ _ same)
  · intro agree
    have hx := cone_change det p cost cost.1 k j short a b z x ax xz bx ne A
    have hy := cone_change det p cost cost.1 k l short b a z y by' yz ay ne.symm A
    rw [show twoCones b a z = twoCones a b z from Finset.union_comm _ _] at hy
    change phase σ d (change _ A u x j) = phase σ d (change _ A u y l)
    rw [hx,hy,propext agree]

/-- On a binary residue, the gate correlation kernel is the sign
character times the active probability. Its square has gain 2 p². -/
theorem binary_character (p : ℝ) (x y : Bool) :
    gateCorr p x y = p * (if x then spin y else 1) := by
  cases x <;> cases y <;> simp [gate_corr,spin]

end
end Foundations.Substitutions.Bell.FaceRace
