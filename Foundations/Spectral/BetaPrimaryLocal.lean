import Mathlib
import Foundations.Spectral.QNativePadicLocalField

/-!
# The β-primary local factor, from the ring alone

For an integer matrix `A` (the companion of the relation) and a prime `p`, `A` acts on
`ℚ_p^n` and preserves the unit lattice `L = {x | ‖x i‖ ≤ 1}`.  The intersection
`L_U = ⋂ₖ Aᵏ L` is the largest sublattice on which `A` is surjective: the unit-eigenvalue
(isometric) part.  Its span `W` is a closed `A`-invariant subspace, and on the quotient
`ℚ_p^n / W` the induced action is topologically nilpotent: it is exactly the part of the
local algebra at `p` where `β` is a non-unit.  For a prime where `A` is invertible over
`ℤ_p` the quotient is zero, so no prime needs to be selected by hand.
-/

namespace Foundations.Spectral.BetaPrimary

open Metric Filter Topology

variable (p : ℕ) [Fact p.Prime] {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)

/-- `A` acting on `ℚ_p^n`. -/
noncomputable def act : (Fin n → ℚ_[p]) →ₗ[ℚ_[p]] (Fin n → ℚ_[p]) :=
  (A.map (Int.castRingHom ℚ_[p])).mulVecLin

/-- The unit lattice of `ℚ_p^n`. -/
def lattice : Set (Fin n → ℚ_[p]) := Metric.closedBall 0 1

theorem lattice_isCompact : IsCompact (lattice p (n := n)) := isCompact_closedBall 0 1

theorem act_mem_lattice {x : Fin n → ℚ_[p]} (hx : x ∈ lattice p (n := n)) :
    act p A x ∈ lattice p (n := n) := by
  rw [lattice, mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one] at hx ⊢
  intro i
  simp only [act, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
    eq_intCast]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ => ?_
  rw [norm_mul]
  exact mul_le_one₀ (Padic.norm_int_le_one _) (norm_nonneg _) (hx j)

theorem act_continuous : Continuous (act p A) :=
  LinearMap.continuous_of_finiteDimensional _

/-- `Aᵏ L`. -/
def S (k : ℕ) : Set (Fin n → ℚ_[p]) := (⇑(act p A))^[k] '' lattice p

theorem S_succ_subset (k : ℕ) : S p A (k + 1) ⊆ S p A k := by
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨act p A y, act_mem_lattice p A hy, by rw [Function.iterate_succ_apply]⟩

theorem S_isCompact (k : ℕ) : IsCompact (S p A k) :=
  (lattice_isCompact p).image ((act_continuous p A).iterate k)

theorem S_antitone : Antitone (S p A) := antitone_nat_of_succ_le (S_succ_subset p A)

/-- The unit part of the lattice: `⋂ₖ Aᵏ L`. -/
def unitLattice : Set (Fin n → ℚ_[p]) := ⋂ k, S p A k

theorem zero_mem_unitLattice : (0 : Fin n → ℚ_[p]) ∈ unitLattice p A := by
  refine Set.mem_iInter.2 fun k => ⟨0, by simp [lattice], ?_⟩
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply']; simp [ih]

theorem unitLattice_isCompact : IsCompact (unitLattice p A) :=
  (S_isCompact p A 0).of_isClosed_subset
    (isClosed_iInter fun k => (S_isCompact p A k).isClosed)
    (Set.iInter_subset _ 0)

/-- `A` is injective once its determinant is nonzero. -/
theorem act_injective (hdet : A.det ≠ 0) : Function.Injective (act p A) := by
  have hd : (A.map (Int.castRingHom ℚ_[p])).det ≠ 0 := by
    have h : (A.map (Int.castRingHom ℚ_[p])).det = (Int.castRingHom ℚ_[p]) A.det :=
      (RingHom.map_det (Int.castRingHom ℚ_[p]) A).symm
    rw [h]
    exact Int.cast_ne_zero.mpr hdet
  have := Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr hd))
  exact this

/-- `A` maps its unit lattice onto itself. -/
theorem act_image_unitLattice (hdet : A.det ≠ 0) :
    (act p A) '' unitLattice p A = unitLattice p A := by
  have hinj := act_injective p A hdet
  apply Set.Subset.antisymm
  · rintro _ ⟨y, hy, rfl⟩
    refine Set.mem_iInter.2 fun k => S_succ_subset p A k ?_
    have hy' := Set.mem_iInter.1 hy k
    obtain ⟨w, hw, rfl⟩ := hy'
    exact ⟨w, hw, by
      have h1 := Function.iterate_succ_apply (⇑(act p A)) k w
      have h2 := Function.iterate_succ_apply' (⇑(act p A)) k w
      exact h1.symm.trans h2⟩
  · intro z hz
    obtain ⟨w₀, hw₀, hz₀⟩ := Set.mem_iInter.1 hz 1
    have h2 : act p A w₀ = z := by simpa using hz₀
    refine ⟨w₀, Set.mem_iInter.2 fun k => ?_, h2⟩
    obtain ⟨w, hw, hzw⟩ := Set.mem_iInter.1 hz (k + 1)
    refine ⟨w, hw, hinj ?_⟩
    have h1 : act p A ((⇑(act p A))^[k] w) = z :=
      (Function.iterate_succ_apply' (⇑(act p A)) k w).symm.trans hzw
    rw [h1, h2]

/-- The span of the unit lattice. -/
noncomputable def unitPart : Submodule ℚ_[p] (Fin n → ℚ_[p]) := Submodule.span ℚ_[p] (unitLattice p A)

theorem unitPart_closed : IsClosed (unitPart p A : Set (Fin n → ℚ_[p])) :=
  Submodule.closed_of_finiteDimensional _

theorem unitPart_map (hdet : A.det ≠ 0) : (unitPart p A).map (act p A) = unitPart p A := by
  unfold unitPart
  rw [Submodule.map_span]
  congr 1
  exact act_image_unitLattice p A hdet

instance unitPart_isClosed : IsClosed (unitPart p A : Set (Fin n → ℚ_[p])) :=
  unitPart_closed p A

/-- The β-primary local space: `ℚ_p^n` modulo the unit part. -/
abbrev Prim : Type := (Fin n → ℚ_[p]) ⧸ unitPart p A

/-- The quotient map onto the β-primary space. -/
noncomputable def mk : (Fin n → ℚ_[p]) →ₗ[ℚ_[p]] Prim p A := (unitPart p A).mkQ

theorem norm_mk_le (x : Fin n → ℚ_[p]) : ‖mk p A x‖ ≤ ‖x‖ :=
  Submodule.Quotient.norm_mk_le (S := unitPart p A) x

instance : ProperSpace (Prim p A) := FiniteDimensional.proper ℚ_[p] (Prim p A)

/-- The action of `A` on the β-primary space. -/
noncomputable def primAct (hdet : A.det ≠ 0) : Prim p A →ₗ[ℚ_[p]] Prim p A :=
  (unitPart p A).mapQ (unitPart p A) (act p A)
    (Submodule.map_le_iff_le_comap.1 (unitPart_map p A hdet).le)

theorem primAct_mk (hdet : A.det ≠ 0) (x : Fin n → ℚ_[p]) :
    primAct p A hdet (mk p A x) = mk p A (act p A x) := rfl

theorem primAct_bijective (hdet : A.det ≠ 0) : Function.Bijective (primAct p A hdet) := by
  have hinj := act_injective p A hdet
  have hsurj : Function.Surjective (act p A) :=
    LinearMap.surjective_of_injective hinj
  constructor
  · intro a b hab
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    have h : act p A u - act p A v ∈ unitPart p A := by
      have := (Submodule.Quotient.eq (unitPart p A)).1 hab
      simpa using this
    have hmem : act p A (u - v) ∈ (unitPart p A).map (act p A) := by
      rw [unitPart_map p A hdet, map_sub]; exact h
    obtain ⟨w, hw, hwe⟩ := hmem
    have : w = u - v := hinj hwe
    rw [this] at hw
    exact (Submodule.Quotient.eq _).2 hw
  · intro q
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨u, rfl⟩ := hsurj v
    exact ⟨Submodule.Quotient.mk u, rfl⟩

/-- The action of `A` on the β-primary space is a homeomorphism. -/
noncomputable def primHomeo (hdet : A.det ≠ 0) : Prim p A ≃ₜ Prim p A :=
  (LinearEquiv.ofBijective (primAct p A hdet) (primAct_bijective p A hdet)
    |>.toContinuousLinearEquiv).toHomeomorph

theorem primHomeo_apply (hdet : A.det ≠ 0) (z : Prim p A) :
    primHomeo p A hdet z = primAct p A hdet z := rfl

/-! ### Contraction: compactness of the decreasing lattices -/

theorem S_eventually_subset_thickening {ε : ℝ} (hε : 0 < ε) :
    ∃ K, ∀ k ≥ K, S p A k ⊆ Metric.thickening ε (unitLattice p A) := by
  by_contra hcon
  push Not at hcon
  let C : ℕ → Set (Fin n → ℚ_[p]) := fun k =>
    S p A k ∩ (Metric.thickening ε (unitLattice p A))ᶜ
  have hCcomp : ∀ k, IsCompact (C k) := fun k =>
    (S_isCompact p A k).inter_right Metric.isOpen_thickening.isClosed_compl
  have hCanti : ∀ k, C (k + 1) ⊆ C k := fun k x hx =>
    ⟨S_succ_subset p A k hx.1, hx.2⟩
  have hCne : ∀ k, (C k).Nonempty := by
    intro k
    obtain ⟨k', hk', hnot⟩ := hcon k
    obtain ⟨x, hxS, hxn⟩ := Set.not_subset.1 hnot
    exact ⟨x, S_antitone p A hk' hxS, hxn⟩
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    C hCanti hCne (hCcomp 0) (fun k => (hCcomp k).isClosed)
  have hxU : x ∈ unitLattice p A :=
    Set.mem_iInter.2 fun k => (Set.mem_iInter.1 hx k).1
  exact (Set.mem_iInter.1 hx 0).2 (Metric.self_subset_thickening hε _ hxU)

theorem primAct_iterate_mk (hdet : A.det ≠ 0) (k : ℕ) (x : Fin n → ℚ_[p]) :
    (primAct p A hdet)^[k] (mk p A x) = mk p A ((⇑(act p A))^[k] x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, primAct_mk, Function.iterate_succ_apply']

theorem mk_unitPart (w : Fin n → ℚ_[p]) (hw : w ∈ unitPart p A) : mk p A w = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 hw

theorem primAct_tendsto_of_mem_lattice (hdet : A.det ≠ 0) {y : Fin n → ℚ_[p]}
    (hy : y ∈ lattice p (n := n)) :
    Tendsto (fun k => (primAct p A hdet)^[k] (mk p A y)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := S_eventually_subset_thickening p A hε
  refine ⟨K, fun k hk => ?_⟩
  rw [primAct_iterate_mk, dist_zero_right]
  have hmem : (⇑(act p A))^[k] y ∈ Metric.thickening ε (unitLattice p A) :=
    hK k hk ⟨y, hy, rfl⟩
  obtain ⟨w, hw, hdw⟩ := Metric.mem_thickening_iff.1 hmem
  have hwW : w ∈ unitPart p A := Submodule.subset_span hw
  calc ‖mk p A ((⇑(act p A))^[k] y)‖
      = ‖mk p A ((⇑(act p A))^[k] y - w)‖ := by
        rw [map_sub, mk_unitPart p A w hwW, sub_zero]
    _ ≤ ‖(⇑(act p A))^[k] y - w‖ := norm_mk_le p A _
    _ < ε := by rwa [← dist_eq_norm]

/-- **β-contraction on the β-primary space**: every point is driven to zero by the
action of `A`. -/
theorem primAct_tendsto_zero (hdet : A.det ≠ 0) (z : Prim p A) :
    Tendsto (fun k => (primAct p A hdet)^[k] z) atTop (𝓝 0) := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  -- scale into the lattice by a power of `p`
  have hp : ‖(p : ℚ_[p])‖ < 1 := by
    rw [Padic.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have hlt : Tendsto (fun m : ℕ => (p : ℚ_[p]) ^ m • x) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ => (p : ℚ_[p]) ^ m) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_norm_lt_one hp
    simpa using h1.smul_const x
  obtain ⟨m, hm⟩ := (hlt.eventually (Metric.closedBall_mem_nhds (0 : Fin n → ℚ_[p]) zero_lt_one)).exists
  have hc : (p : ℚ_[p]) ^ m ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have hbase := primAct_tendsto_of_mem_lattice p A hdet (y := (p : ℚ_[p]) ^ m • x) hm
  have hscaled := hbase.const_smul ((p : ℚ_[p]) ^ m)⁻¹
  rw [smul_zero] at hscaled
  have hlin : ∀ (w : Prim p A) k, (primAct p A hdet)^[k] ((p : ℚ_[p]) ^ m • w) =
      (p : ℚ_[p]) ^ m • (primAct p A hdet)^[k] w := by
    intro w k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, map_smul, Function.iterate_succ_apply']
  refine hscaled.congr fun k => ?_
  show ((p : ℚ_[p]) ^ m)⁻¹ • (primAct p A hdet)^[k] (mk p A ((p : ℚ_[p]) ^ m • x)) =
    (primAct p A hdet)^[k] (mk p A x)
  rw [map_smul, hlin, inv_smul_smul₀ hc]

/-! ### The unit part vanishes when `A` is `p`-adically small -/

theorem norm_act_le {c : ℝ} (hc : 0 ≤ c) (hA : ∀ i j, ‖((A i j : ℤ) : ℚ_[p])‖ ≤ c)
    (y : Fin n → ℚ_[p]) : ‖act p A y‖ ≤ c * ‖y‖ := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hc (norm_nonneg _))]
  intro i
  simp only [act, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
    eq_intCast]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (mul_nonneg hc (norm_nonneg _)) fun j _ => ?_
  rw [norm_mul]
  exact mul_le_mul (hA i j) (norm_le_pi_norm y j) (norm_nonneg _) hc

theorem unitLattice_subset_zero {c : ℝ} (hc0 : 0 ≤ c) (hc : c < 1)
    (hA : ∀ i j, ‖((A i j : ℤ) : ℚ_[p])‖ ≤ c) : unitLattice p A ⊆ {0} := by
  intro x hx
  have hk : ∀ k, ‖x‖ ≤ c ^ k := by
    intro k
    obtain ⟨y, hy, rfl⟩ := Set.mem_iInter.1 hx k
    have hy1 : ‖y‖ ≤ 1 := by simpa [lattice] using hy
    have : ∀ k, ‖(⇑(act p A))^[k] y‖ ≤ c ^ k * ‖y‖ := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        calc ‖act p A ((⇑(act p A))^[k] y)‖ ≤ c * ‖(⇑(act p A))^[k] y‖ :=
              norm_act_le p A hc0 hA _
          _ ≤ c * (c ^ k * ‖y‖) := mul_le_mul_of_nonneg_left ih hc0
          _ = c ^ (k + 1) * ‖y‖ := by ring
    calc ‖(⇑(act p A))^[k] y‖ ≤ c ^ k * ‖y‖ := this k
      _ ≤ c ^ k * 1 := mul_le_mul_of_nonneg_left hy1 (pow_nonneg hc0 k)
      _ = c ^ k := mul_one _
  have hlim : Tendsto (fun k : ℕ => c ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc
  have : ‖x‖ ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds hlim hk
  exact norm_le_zero_iff.1 this

theorem unitPart_eq_bot {c : ℝ} (hc0 : 0 ≤ c) (hc : c < 1)
    (hA : ∀ i j, ‖((A i j : ℤ) : ℚ_[p])‖ ≤ c) : unitPart p A = ⊥ := by
  apply le_antisymm _ bot_le
  refine Submodule.span_le.2 fun x hx => ?_
  have := unitLattice_subset_zero p A hc0 hc hA hx
  simp only [Set.mem_singleton_iff] at this
  simp [this]

theorem mk_injective_of_unitPart_eq_bot (h : unitPart p A = ⊥) :
    Function.Injective (mk p A) := by
  intro u v huv
  have : u - v ∈ unitPart p A := by
    have := (Submodule.Quotient.eq (unitPart p A)).1 huv
    simpa using this
  rw [h, Submodule.mem_bot] at this
  exact sub_eq_zero.1 this

end Foundations.Spectral.BetaPrimary
