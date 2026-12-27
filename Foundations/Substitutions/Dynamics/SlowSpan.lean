import Foundations.Substitutions.Dynamics.TileChains

/-! Enough independent slow chains make every closed chain slow. -/

namespace PisotSpec.SlowSpan

open Matrix Subst NonunitReturnSeparation OrderedSourceRefinement StaggeredReturnFamily
open OrderedResidueSupport OrderedShiftTurns ExposedPairExclusion DigitOccupancy SignedBlockBudget
open NormGapPacking LevelBalance RareJointZero ResetBranching ForkPersistence ForkItinerary TileChains

variable {n : ℕ}

/-- Evaluation of a Laurent polynomial against a function on the lattice. -/
noncomputable def ev (h : (Fin n → ℤ) → ℝ) (f : Lau n) : ℝ := ∑ v ∈ f.coeff.support, (f.coeff v : ℝ) * h v

theorem ev_eq (h : (Fin n → ℤ) → ℝ) (f : Lau n) (s : Finset (Fin n → ℤ)) (hs : f.coeff.support ⊆ s) :
    ev h f = ∑ v ∈ s, (f.coeff v : ℝ) * h v := by
  refine Finset.sum_subset hs fun v _ hv => ?_
  rw [Finsupp.notMem_support_iff.mp hv]
  simp

theorem ev_add (h : (Fin n → ℤ) → ℝ) (f g : Lau n) : ev h (f+g) = ev h f + ev h g := by
  classical
  let s := f.coeff.support ∪ g.coeff.support
  have hfg : (f+g).coeff.support ⊆ s := by
    rw [AddMonoidAlgebra.coeff_add]
    exact Finsupp.support_add
  rw [ev_eq h (f+g) s hfg, ev_eq h f s Finset.subset_union_left, ev_eq h g s Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  push_cast
  ring

theorem ev_zero (h : (Fin n → ℤ) → ℝ) : ev h 0 = 0 := by simp [ev]

theorem ev_sum {ι : Type*} (h : (Fin n → ℤ) → ℝ) (s : Finset ι) (f : ι → Lau n) :
    ev h (∑ i ∈ s, f i) = ∑ i ∈ s, ev h (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ev_zero]
  | insert a s hs ih => rw [Finset.sum_insert hs, Finset.sum_insert hs, ev_add, ih]

theorem ev_neg (h : (Fin n → ℤ) → ℝ) (f : Lau n) : ev h (-f) = -ev h f := by
  have := ev_add h f (-f)
  rw [add_neg_cancel, ev_zero] at this
  linarith

theorem ev_sub (h : (Fin n → ℤ) → ℝ) (f g : Lau n) : ev h (f-g) = ev h f - ev h g := by
  rw [sub_eq_add_neg, ev_add, ev_neg, sub_eq_add_neg]

theorem ev_single (h : (Fin n → ℤ) → ℝ) (v : Fin n → ℤ) (c : ℤ) : ev h (AddMonoidAlgebra.single v c) = c * h v := by
  classical
  rw [ev_eq h _ {v}]
  · simp
  · rw [AddMonoidAlgebra.coeff_single]; exact Finsupp.support_single_subset

theorem ev_mon (h : (Fin n → ℤ) → ℝ) (v : Fin n → ℤ) : ev h (mon v) = h v := by rw [mon, ev_single]; simp

theorem ev_mon_mul (h : (Fin n → ℤ) → ℝ) (u : Fin n → ℤ) (f : Lau n) :
    ev h (mon u * f) = ev (fun v => h (u+v)) f := by
  conv_lhs => rw [expand f]
  rw [Finset.mul_sum, ev_sum]
  unfold ev
  refine Finset.sum_congr rfl fun v _ => ?_
  have := ev_single h (u+v) (f.coeff v)
  rw [mon, AddMonoidAlgebra.single_mul_single, one_mul]
  unfold ev at this
  rw [this]

theorem ev_linear (h h' : (Fin n → ℤ) → ℝ) (c : ℝ) (f : Lau n) : ev (fun v => c * h v + h' v) f = c * ev h f + ev h' f := by
  unfold ev
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ => by ring

theorem ev_bd (h : (Fin n → ℤ) → ℝ) (X : Fin n → Lau n) :
    ev h (bd X) = ∑ a, ev (fun v => h (Pi.single a 1 + v) - h v) (X a) := by
  unfold bd
  rw [ev_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sub_mul, one_mul, ev_sub, ev_mon_mul]
  unfold ev
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun v _ => by ring

/-- A closed chain has zero signed count of each letter. -/
theorem aug_zero {X : Fin n → Lau n} (closed : bd X = 0) (c : Fin n) : ev (fun _ => 1) (X c) = 0 := by
  have h := ev_bd (fun v => (v c : ℝ)) X
  rw [closed, ev_zero, Finset.sum_eq_single c] at h
  · rw [h]
    congr 1
    funext v
    simp
  · intro a _ ne
    have : (fun v : Fin n → ℤ => (((Pi.single a 1 + v : Fin n → ℤ) c : ℤ) : ℝ) - (v c : ℝ)) = fun _ => 0 := by
      funext v
      simp [ne.symm]
    rw [this]
    simp [ev]
  · simp

/-- Signed first moment in the length direction. -/
noncomputable def moment (ell : Fin n → ℝ) (X : Fin n → Lau n) : Fin n → ℝ := fun b => ev (observedLength ell) (X b)

theorem moment_len {X : Fin n → Lau n} (ell : Fin n → ℝ) (closed : bd X = 0) : ∑ a, ell a * moment ell X a = 0 := by
  have h := ev_bd (fun v => observedLength ell v ^ 2) X
  rw [closed, ev_zero] at h
  have e (a : Fin n) : ev (fun v => observedLength ell (Pi.single a 1 + v)^2 - observedLength ell v^2) (X a) =
      2 * (ell a * moment ell X a) := by
    have : (fun v : Fin n → ℤ => observedLength ell (Pi.single a 1 + v)^2 - observedLength ell v^2) =
        fun v => (2*ell a) * observedLength ell v + (ell a^2) * 1 := by
      funext v
      rw [length_add, length_single]; ring
    rw [this, ev_linear]
    have z : ev (fun _ : Fin n → ℤ => ell a^2 * 1) (X a) = 0 := by
      have := ev_linear (fun _ => 1) (fun _ => 0) (ell a^2) (X a)
      simp only [add_zero] at this
      rw [this, aug_zero closed]
      simp [ev]
    rw [z]
    unfold moment
    ring
  rw [Finset.sum_congr rfl fun a _ => e a, ← Finset.mul_sum] at h
  linarith

/-- The exponential series of the length: the ring map `mon v ↦ exp (ℓ(v) X)` into formal power
series. Its constant term is the augmentation and its linear term is the first moment. -/
noncomputable def expSeries (ell : Fin n → ℝ) : Lau n →+* PowerSeries ℝ :=
  (AddMonoidAlgebra.lift ℤ (PowerSeries ℝ) (Fin n → ℤ)
    { toFun := fun v => PowerSeries.rescale (observedLength ell v.toAdd) (PowerSeries.exp ℝ)
      map_one' := by
        rw [toAdd_one, show observedLength ell (0 : Fin n → ℤ) = 0 by simp [observedLength],
          PowerSeries.rescale_zero]
        simp
      map_mul' := fun u v => by
        rw [toAdd_mul, length_add, ← PowerSeries.exp_mul_exp_eq_exp_add] }).toRingHom

theorem expSeries_eq (ell : Fin n → ℝ) (f : Lau n) :
    expSeries ell f = ∑ v ∈ f.coeff.support,
      (f.coeff v : ℝ) • PowerSeries.rescale (observedLength ell v) (PowerSeries.exp ℝ) := by
  unfold expSeries
  change AddMonoidAlgebra.lift ℤ (PowerSeries ℝ) (Fin n → ℤ) _ f = _
  rw [AddMonoidAlgebra.lift_apply]
  unfold Finsupp.sum
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Int.cast_smul_eq_zsmul]
  rfl

theorem coeff_expSeries (ell : Fin n → ℝ) (m : ℕ) (f : Lau n) :
    PowerSeries.coeff m (expSeries ell f) =
      ev (fun v => observedLength ell v ^ m * (algebraMap ℚ ℝ (1 / m.factorial))) f := by
  rw [expSeries_eq, map_sum]
  unfold ev
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [map_smul, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, smul_eq_mul]

theorem constantCoeff_expSeries (ell : Fin n → ℝ) (f : Lau n) :
    PowerSeries.coeff 0 (expSeries ell f) = ev (fun _ => 1) f := by
  rw [coeff_expSeries]; simp

theorem coeff_one_expSeries (ell : Fin n → ℝ) (f : Lau n) :
    PowerSeries.coeff 1 (expSeries ell f) = ev (observedLength ell) f := by
  rw [coeff_expSeries]; simp

/-- A minor with nonzero first moments is a nonzero polynomial: in the exponential series every
entry is `X` times a series whose constant term is its first moment. -/
theorem det_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (ell : Fin n → ℝ) (A : Matrix ι ι (Lau n))
    (zero : ∀ i j, ev (fun _ => 1) (A i j) = 0)
    (ne : (Matrix.of fun i j => ev (observedLength ell) (A i j)).det ≠ 0) : A.det ≠ 0 := by
  intro z
  apply ne
  let B : Matrix ι ι (PowerSeries ℝ) :=
    Matrix.of fun i j => PowerSeries.mk fun m => PowerSeries.coeff (m+1) (expSeries ell (A i j))
  have split : A.map (expSeries ell) = (PowerSeries.X : PowerSeries ℝ) • B := by
    ext i j m
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, B, Matrix.of_apply]
    rcases m with _ | m
    · rw [PowerSeries.coeff_zero_X_mul, constantCoeff_expSeries, zero i j]
    · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]
  have hdet : expSeries ell A.det = PowerSeries.X ^ Fintype.card ι * B.det := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, split, Matrix.det_smul]
  rw [z, map_zero] at hdet
  have hB : B.det = 0 := (mul_eq_zero.mp hdet.symm).resolve_left (pow_ne_zero _ PowerSeries.X_ne_zero)
  have cc := congrArg PowerSeries.constantCoeff hB
  rw [map_zero, RingHom.map_det] at cc
  convert cc using 2
  ext i j
  simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply, B,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, zero_add, coeff_one_expSeries]

section Inflation

variable {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}

theorem ev_mu_len (lengths : sigma.LengthVec beta ell) (k : ℕ) (f : Lau n) :
    ev (observedLength ell) (mu sigma k f) = beta^k * ev (observedLength ell) f := by
  conv_lhs => rw [expand f, map_sum, ev_sum]
  simp only [mu_single, ev_single, length_pow lengths]
  simp only [SlowSpan.ev]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => by ring

theorem ev_mu_one (k : ℕ) (f : Lau n) : ev (fun _ => 1) (mu sigma k f) = ev (fun _ => 1) f := by
  conv_lhs => rw [expand f, map_sum, ev_sum]
  simp only [mu_single, ev_single]
  simp only [SlowSpan.ev]

theorem mu_ne_zero_of_ev (lengths : sigma.LengthVec beta ell) (hb : 0 < beta) (K : ℕ) {f : Lau n}
    (h : ev (observedLength ell) f ≠ 0) : mu sigma K f ≠ 0 := by
  intro z
  have e := ev_mu_len lengths K f
  rw [z, ev_zero] at e
  exact h ((mul_eq_zero.mp e.symm).resolve_left (pow_pos hb K).ne')

end Inflation

section Span

variable {p : ℕ} {sigma : Subst (p+1)} {beta : ℝ} {ell : Fin (p+1) → ℝ}

/-- Cramer: enough slow closed chains with independent moments, ghosts dying after `K` steps. -/
theorem all_slow (lengths : sigma.LengthVec beta ell) (hb : 0 < beta) {K : ℕ}
    (nil : ∀ D, observedLength ell D = 0 → (sigma.mat^K) *ᵥ D = 0) (X : Fin p → Fin (p+1) → Lau (p+1))
    (closed : ∀ j, bd (X j) = 0) (slow : ∀ j, Slow sigma ell (X j))
    (indep : LinearIndependent ℝ (fun j => moment ell (X j))) (Z : Fin (p+1) → Lau (p+1)) (hZ : bd Z = 0) :
    Slow sigma ell Z := by
  classical
  let A : Matrix (Fin p) (Fin p) (Lau (p+1)) := Matrix.of fun i j => X j i.succ
  have real : (Matrix.of fun i j => ev (observedLength ell) (A i j)).det ≠ 0 := by
    intro z
    obtain ⟨t,t0,ht⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr z
    apply t0
    have all : ∑ j, t j • moment ell (X j) = 0 := by
      have succ (i : Fin p) : (∑ j, t j • moment ell (X j)) i.succ = 0 := by
        have h := congrFun ht i
        simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at h
        rw [Finset.sum_apply]
        rw [← h]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [A, moment, mul_comm]
      have len : ∑ a, ell a * (∑ j, t j • moment ell (X j)) a = 0 := by
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun j _ => ?_
        have := moment_len ell (closed j)
        calc ∑ a, ell a * (t j * moment ell (X j) a) = t j * ∑ a, ell a * moment ell (X j) a := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
          _ = 0 := by rw [this, mul_zero]
      rw [Fin.sum_univ_succ] at len
      simp only [succ, mul_zero, Finset.sum_const_zero, add_zero] at len
      have z0 := (mul_eq_zero.mp len).resolve_left (lengths.1 0).ne'
      funext a
      refine Fin.cases z0 (fun i => succ i) a
    funext j
    exact Fintype.linearIndependent_iff.mp indep t all j
  have detA : A.det ≠ 0 := det_ne_zero ell A (fun i j => aug_zero (closed j) i.succ) real
  let w : Lau (p+1) := mon (Pi.single 0 1) - 1
  have w0 : w ≠ 0 := by
    intro h
    have := congrArg (ev (observedLength ell)) h
    simp only [w] at this
    rw [ev_sub, ev_mon, ev_zero, length_single, ← mon_zero, ev_mon] at this
    simp only [observedLength, Pi.zero_apply, Int.cast_zero, mul_zero, Finset.sum_const_zero, sub_zero] at this
    exact (lengths.1 0).ne' this
  let b : Fin p → Lau (p+1) := fun i => Z i.succ
  let c : Fin p → Lau (p+1) := A.cramer b
  have cram : A *ᵥ c = A.det • b := A.mulVec_cramer b
  have rows (i : Fin p) : A.det * Z i.succ = ∑ j, c j * X j i.succ := by
    have := congrFun cram i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, A, Matrix.of_apply] at this
    rw [← this]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have first : w * (A.det * Z 0) = w * ∑ j, c j * X j 0 := by
    have h₁ : bd (A.det • Z - ∑ j, c j • X j) = 0 := by
      rw [bd_sub, bd_smul, hZ, mul_zero, bd_sum, zero_sub, neg_eq_zero]
      exact Finset.sum_eq_zero fun j _ => by rw [bd_smul, closed, mul_zero]
    unfold bd at h₁
    rw [Fin.sum_univ_succ] at h₁
    have z : ∑ i : Fin p, (mon (Pi.single i.succ 1) - 1) * (A.det • Z - ∑ j, c j • X j) i.succ = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have : (A.det • Z - ∑ j, c j • X j) i.succ = 0 := by
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
        rw [rows i, sub_self]
      rw [this, mul_zero]
    rw [z, add_zero] at h₁
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, mul_sub] at h₁
    exact sub_eq_zero.mp h₁
  have whole : w • (A.det • Z) = ∑ j, (w * c j) • X j := by
    funext a
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    have e : ∑ j, w * c j * X j a = w * ∑ j, c j * X j a := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
    rw [e]
    refine Fin.cases first (fun i => ?_) a
    rw [rows i]
  have detK : mu sigma K A.det ≠ 0 := by
    rw [RingHom.map_det]
    refine det_ne_zero ell _ (fun i j => ?_) ?_
    · simp only [RingHom.mapMatrix_apply, Matrix.map_apply]
      rw [ev_mu_one]
      exact aug_zero (closed j) i.succ
    · have e : (Matrix.of fun i j => ev (observedLength ell) (((mu sigma K).mapMatrix A) i j)) =
          beta^K • Matrix.of fun i j => ev (observedLength ell) (A i j) := by
        ext i j
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
        rw [ev_mu_len lengths]
      rw [e, Matrix.det_smul]
      exact mul_ne_zero (pow_ne_zero _ (pow_pos hb K).ne') real
  have ew : ev (observedLength ell) w ≠ 0 := by
    intro this
    simp only [w] at this
    rw [ev_sub, ev_mon, length_single, ← mon_zero, ev_mon] at this
    simp only [observedLength, Pi.zero_apply, Int.cast_zero, mul_zero, Finset.sum_const_zero, sub_zero] at this
    exact (lengths.1 0).ne' this
  have wK : mu sigma K w ≠ 0 := mu_ne_zero_of_ev lengths hb K ew
  refine Slow.of_smul lengths hb nil detK (Slow.of_smul lengths hb nil wK ?_)
  rw [whole]
  exact Slow.sum lengths hb.le _ _ fun j _ => (slow j).smul lengths hb.le _

/-- It is enough that no functional besides the length kills all slow moments. -/
theorem all_slow_of_annihilator (lengths : sigma.LengthVec beta ell) (hb : 0 < beta)
    {K : ℕ} (nil : ∀ D, observedLength ell D = 0 → (sigma.mat^K) *ᵥ D = 0)
    (only : ∀ φ : Fin (p+1) → ℝ, (∀ X, bd X = 0 → Slow sigma ell X → ∑ a, φ a * moment ell X a = 0) →
      ∃ c : ℝ, φ = c • ell) (Z : Fin (p+1) → Lau (p+1)) (hZ : bd Z = 0) : Slow sigma ell Z := by
  classical
  let S : Set (Fin (p+1) → ℝ) := {y | ∃ X, bd X = 0 ∧ Slow sigma ell X ∧ moment ell X = y}
  have dim : p ≤ Module.finrank ℝ (Submodule.span ℝ S) := by
    by_contra! lt
    let V := Submodule.span ℝ S
    -- the annihilator has dimension at least two
    have ann := Subspace.finrank_add_finrank_dualAnnihilator_eq V
    rw [Module.finrank_fin_fun] at ann
    have two : 1 < Module.finrank ℝ V.dualAnnihilator := by
      have : Module.finrank ℝ V < p := lt
      omega
    have in_line : ∀ ψ ∈ V.dualAnnihilator, ∃ c : ℝ, ψ = c • (Fintype.linearCombination ℝ (fun a => ell a) : (Fin (p+1) → ℝ) →ₗ[ℝ] ℝ) := by
      intro ψ hψ
      rw [Submodule.mem_dualAnnihilator] at hψ
      have rep (y : Fin (p+1) → ℝ) : ψ y = ∑ a, ψ (Pi.single a 1) * y a := by
        conv_lhs => rw [← Finset.univ_sum_single y]
        rw [map_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        have : (Pi.single a (y a) : Fin (p+1) → ℝ) = y a • Pi.single a 1 := by
          rw [← Pi.single_smul, smul_eq_mul, mul_one]
        rw [this, map_smul, smul_eq_mul, mul_comm]
      obtain ⟨c,hc⟩ := only (fun a => ψ (Pi.single a 1)) fun X h₁ h₂ => by
        rw [← rep]
        exact hψ _ (Submodule.subset_span ⟨X,h₁,h₂,rfl⟩)
      refine ⟨c,LinearMap.ext fun y => ?_⟩
      rw [rep]
      have hc' (a) := congrFun hc a
      simp only [Pi.smul_apply, smul_eq_mul] at hc'
      simp only [hc', LinearMap.smul_apply, Fintype.linearCombination_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    have le : V.dualAnnihilator ≤ Submodule.span ℝ {(Fintype.linearCombination ℝ (fun a => ell a) : (Fin (p+1) → ℝ) →ₗ[ℝ] ℝ)} := by
      intro ψ hψ
      obtain ⟨c,rfl⟩ := in_line ψ hψ
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    have card := finrank_span_le_card (R := ℝ) ({(Fintype.linearCombination ℝ (fun a => ell a) : (Fin (p+1) → ℝ) →ₗ[ℝ] ℝ)} : Set ((Fin (p+1) → ℝ) →ₗ[ℝ] ℝ))
    simp only [Set.toFinset_singleton, Finset.card_singleton] at card
    have := (Submodule.finrank_mono le).trans card
    omega
  obtain ⟨b,bS,spanb,indep⟩ := exists_linearIndependent ℝ S
  have fin : b.Finite := indep.setFinite
  have card : Module.finrank ℝ (Submodule.span ℝ b) = fin.toFinset.card := by
    have : Fintype b := fin.fintype
    rw [finrank_span_set_eq_card indep, Set.Finite.toFinset_eq_toFinset fin]
  rw [spanb] at card
  rw [card] at dim
  obtain ⟨t,tb,tc⟩ := Finset.exists_subset_card_eq dim
  let e : Fin p ≃ t := (t.equivFinOfCardEq tc).symm
  have mem (j : Fin p) : ((e j : t) : Fin (p+1) → ℝ) ∈ b := by
    have := tb (e j).2
    exact (Set.Finite.mem_toFinset fin).mp this
  choose X h₁ h₂ h₃ using fun j => bS (mem j)
  refine all_slow lengths hb nil X h₁ h₂ ?_ Z hZ
  have : (fun j => moment ell (X j)) = fun j => ((⟨_,mem j⟩ : b) : Fin (p+1) → ℝ) := by funext j; exact h₃ j
  rw [this]
  refine indep.comp (fun j => (⟨_,mem j⟩ : b)) ?_
  intro i j h
  have := congrArg Subtype.val h
  exact e.injective (Subtype.ext this)


end Span

end PisotSpec.SlowSpan
