import Foundations.Substitutions.Dynamics.LiteralCutGluing

/-! What nested recutting allows a fixed exterior source to read.

`spaced_residuals` upgrades independence of the flip modes to exact
orthogonality. `fixed_source_reads_few_modes` bounds how many of those
modes one fixed vector can read. `two_class_loss` isolates the part of the
owner bound that uses neither the second sheet nor its offset. -/

namespace PisotSpec.CutModeOrthogonality

open scoped InnerProductSpace
open PisotSpec.LiteralCutGluing StaggeredReturnFamily

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The part of the flip at cut `(i+1)*S` not visible at cut `i*S`. -/
noncomputable def residual (K : ℕ → Submodule ℝ H)
    [∀ j, (K j).HasOrthogonalProjection] (f : ℕ → H) (S i : ℕ) : H :=
  f ((i+1)*S) - (K (i*S)).starProjection (f ((i+1)*S))

/-- Persistent distance from an earlier cut gives exactly orthogonal modes
of uniformly positive norm. No independence is assumed. -/
theorem spaced_residuals (K : ℕ → Submodule ℝ H) (mono : Monotone K)
    [∀ j, (K j).HasOrthogonalProjection] (f : ℕ → H) (S : ℕ) (gap : ℝ)
    (mem : ∀ k, f k ∈ K k) (unit : ∀ k, ‖f k‖ ≤ 1)
    (far : ∀ j, ∀ z ∈ K j, gap ≤ ‖f (j+S) - z‖^2) :
    (∀ i j, i ≠ j → ⟪residual K f S i, residual K f S j⟫_ℝ = 0) ∧
      ∀ i, gap ≤ ‖residual K f S i‖^2 ∧ ‖residual K f S i‖ ≤ 1 := by
  have inside (i : ℕ) : residual K f S i ∈ K ((i+1)*S) :=
    (K _).sub_mem (mem _) (mono (Nat.mul_le_mul_right S (Nat.le_succ i))
      (Submodule.starProjection_apply_mem _ _))
  have perp (i : ℕ) : residual K f S i ∈ (K (i*S))ᗮ :=
    Submodule.sub_starProjection_mem_orthogonal _
  have earlier {i j : ℕ} (h : i < j) :
      ⟪residual K f S i, residual K f S j⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal _ _).mp (perp j) _
      (mono (Nat.mul_le_mul_right S h) (inside i))
  refine ⟨fun i j h => ?_, fun i => ⟨?_, ?_⟩⟩
  · rcases lt_or_gt_of_ne h with h | h
    · exact earlier h
    · rw [real_inner_comm]; exact earlier h
  · have key := far (i*S) _ (Submodule.starProjection_apply_mem (K (i*S)) (f ((i+1)*S)))
    have e : i*S+S = (i+1)*S := by ring
    rw [e] at key
    exact key
  · let y := f ((i+1)*S)
    let z := (K (i*S)).starProjection y
    have o : ⟪z, y - z⟫_ℝ = 0 := (Submodule.mem_orthogonal _ _).mp (perp i) z
      (Submodule.starProjection_apply_mem _ _)
    have py := norm_add_sq_real z (y-z)
    rw [add_sub_cancel, o] at py
    have hy : ‖y‖ ≤ 1 := unit _
    change ‖y - z‖ ≤ 1
    nlinarith [sq_nonneg ‖z‖, norm_nonneg y, norm_nonneg (y-z)]

/-- A vector held fixed under recutting can read only finitely many of the
orthogonal modes at a given strength, with an explicit bound. -/
theorem fixed_source_reads_few_modes (r : ℕ → H)
    (orth : ∀ i j, i ≠ j → ⟪r i, r j⟫_ℝ = 0) (short : ∀ i, ‖r i‖ ≤ 1)
    (x : H) (ε : ℝ) (pos : 0 < ε) (s : Finset ℕ)
    (reads : ∀ i ∈ s, ε ≤ |⟪r i, x⟫_ℝ|) :
    (s.card : ℝ) * ε^2 ≤ ‖x‖^2 := by
  have nonzero (i : s) : 0 < ‖r i‖ := by
    rw [norm_pos_iff]
    intro h
    have := reads i i.property
    rw [h, inner_zero_left, abs_zero] at this
    linarith
  let e : s → H := fun i => (‖r i‖)⁻¹ • r i
  have on : Orthonormal ℝ e := by
    refine ⟨fun i => ?_, fun i j h => ?_⟩
    · simp only [e, norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ (nonzero i).ne'
    · simp only [e, real_inner_smul_left, real_inner_smul_right]
      rw [orth i j (fun q => h (Subtype.ext q))]
      simp
  have bessel := on.sum_inner_products_le (s := Finset.univ) x
  refine le_trans ?_ bessel
  have each (i : s) : ε^2 ≤ ‖⟪e i, x⟫_ℝ‖^2 := by
    have hr := reads i i.property
    have big : ε ≤ ‖⟪e i, x⟫_ℝ‖ := by
      simp only [e, real_inner_smul_left, Real.norm_eq_abs, abs_mul, abs_inv, abs_norm]
      refine hr.trans (le_mul_of_one_le_left (abs_nonneg _) ?_)
      exact (one_le_inv₀ (nonzero i)).mpr (short i)
    exact pow_le_pow_left₀ pos.le big 2
  calc
    (s.card : ℝ)*ε^2 = ∑ _i : s, ε^2 := by simp
    _ ≤ _ := Finset.sum_le_sum fun i _ => each i

/-- A charge inherited by every child is constant along a connected class.
Hence one state-dependent charge cannot survive all recuttings and still
tell two states apart. -/
theorem inherited_charge_constant {A C : Type*} (child : A → A → Prop) (charge : A → C)
    (inherits : ∀ a b, child a b → charge b = charge a)
    {a b : A} (path : Relation.ReflTransGen child a b) : charge b = charge a := by
  induction path with
  | refl => rfl
  | tail _ step ih => exact (inherits _ _ step).trans ih

/-- The uniform flip loss for an arbitrary two-valued label on one word
system. There is no second sheet, offset, or noncoincidence hypothesis. -/
theorem two_class_loss {A : Type*} (F : A → List A) (weight : A → ℝ)
    (beta m B : ℝ) (hb : 0 < beta) (hm : 0 < m) (hB : 0 < B)
    (lower : ∀ a, m ≤ weight a) (upper : ∀ a, weight a ≤ B)
    (one : ∀ a, ((F a).map weight).sum = beta * weight a)
    (inside : A → Prop) (R : ℕ)
    (seen : ∀ a, (∃ d ∈ wordIter F R a, inside d) ∧ ∃ d ∈ wordIter F R a, ¬ inside d) :
    ∃ gap : ℝ, 0 < gap ∧ ∀ a k,
      let total := beta^(k+R)*weight a
      let p := classMass (wordIter F (k+R) a) weight inside / total
      let q := classMass (wordIter F (k+R) a) weight (fun d => ¬ inside d) / total
      p + q = 1 → ∀ z : ℝ, gap ≤ p*(1-z)^2 + q*(-1-z)^2 := by
  let δ := m/(B*beta^R)
  have hδ : 0 < δ := div_pos hm (mul_pos hB (pow_pos hb _))
  refine ⟨4*δ^2, by positivity, fun a k => ?_⟩
  dsimp only
  intro total z
  have tot : 0 < beta^(k+R)*weight a :=
    mul_pos (pow_pos hb _) (hm.trans_le (lower a))
  have floor (P : A → Prop) (h : ∀ a, ∃ d ∈ wordIter F R a, P d) :
      δ ≤ classMass (wordIter F (k+R) a) weight P / (beta^(k+R)*weight a) :=
    (le_div_iff₀ tot).mpr
      (owner_class_mass_floor F weight beta m B hb hm hB lower upper one P R h a k)
  rw [owner_phase_coarse_error _ _ z total]
  exact (owner_phase_uniform_loss _ _ δ total hδ (floor _ fun a => (seen a).1)
    (floor _ fun a => (seen a).2)).2.trans (le_add_of_nonneg_right (sq_nonneg _))

end PisotSpec.CutModeOrthogonality

