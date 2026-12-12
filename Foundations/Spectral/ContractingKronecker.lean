import Mathlib

/-!
# A contracting invariant subgroup that spans is dense

Let `V` be a finite-dimensional real normed space, `f : V → V` an injective linear map
all of whose iterates tend to zero (the stable action of a contracting companion matrix), and
`Λ` an `f`-invariant subgroup spanning `V` (for example the stable projection of `ℤⁿ`).
Then `Λ` is dense in `V`.

This is the Kronecker density of the stable projection of `ℤⁿ`, proved without Pontryagin
duality and without any independence hypothesis on coordinates: the closed subgroup
`C = closure Λ` is `f`-invariant; its maximal real subspace `E` is `f`-invariant and `f`
restricts to an automorphism of `E`; if `C ≠ E`, the images `fᵏ c` in `V ⧸ E` are nonzero and
tend to zero, and their normalised directions have a limit `u` with `ℝ u ⊆ C` modulo `E`
(a closed subgroup with arbitrarily small nonzero elements contains a line), contradicting the
maximality of `E`.
-/

namespace Foundations.Spectral.ContractingKronecker

open Filter Topology Metric

theorem closure_eq_univ_of_contracting_invariant
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (f : V →ₗ[ℝ] V) (hinj : Function.Injective f)
    (hlim : ∀ x, Tendsto (fun k => (⇑f)^[k] x) atTop (𝓝 0))
    (Λ : AddSubgroup V) (hinv : ∀ x ∈ Λ, f x ∈ Λ)
    (hspan : Submodule.span ℝ (Λ : Set V) = ⊤) :
    closure (Λ : Set V) = Set.univ := by
  have hfc : Continuous f := LinearMap.continuous_of_finiteDimensional f
  set C : AddSubgroup V := Λ.topologicalClosure with hCdef
  have hCclosed : IsClosed (C : Set V) := AddSubgroup.isClosed_topologicalClosure Λ
  have hCcl : (C : Set V) = closure (Λ : Set V) := rfl
  have hΛC : (Λ : Set V) ⊆ C := subset_closure
  have hCinv : ∀ x ∈ C, f x ∈ C := by
    intro x hx
    have h1 : f x ∈ closure (f '' (Λ : Set V)) := image_closure_subset_closure_image hfc ⟨x, hx, rfl⟩
    have h2 : f '' (Λ : Set V) ⊆ Λ := by
      rintro _ ⟨y, hy, rfl⟩; exact hinv y hy
    exact closure_mono h2 h1
  -- the maximal subspace contained in `C`
  let E : Submodule ℝ V :=
    { carrier := {x | ∀ t : ℝ, t • x ∈ C}
      zero_mem' := fun t => by simp
      add_mem' := fun {x y} hx hy t => by rw [smul_add]; exact C.add_mem (hx t) (hy t)
      smul_mem' := fun c x hx t => by rw [smul_smul]; exact hx _ }
  have hEmem : ∀ x, x ∈ E ↔ ∀ t : ℝ, t • x ∈ C := fun x => Iff.rfl
  have hEC : ∀ x ∈ E, x ∈ C := fun x hx => by simpa using (hEmem x).1 hx 1
  have hEinv : ∀ x ∈ E, f x ∈ E := by
    intro x hx t
    rw [← map_smul]
    exact hCinv _ ((hEmem x).1 hx t)
  have hfE : ∀ w, f w ∈ E → w ∈ E := by
    intro w hw
    let g : E →ₗ[ℝ] E := f.restrict hEinv
    have hg : Function.Injective g := by
      intro a b hab
      apply Subtype.ext
      apply hinj
      exact congrArg Subtype.val hab
    obtain ⟨e, he⟩ := (LinearMap.injective_iff_surjective.1 hg) ⟨f w, hw⟩
    have : f (e : V) = f w := congrArg Subtype.val he
    rw [← hinj this]
    exact e.2
  have hiter : ∀ (k : ℕ) w, (⇑f)^[k] w ∈ E → w ∈ E := by
    intro k
    induction k with
    | zero => intro w hw; exact hw
    | succ k ih =>
      intro w hw
      apply ih
      apply hfE
      have h := hw
      rwa [Function.iterate_succ_apply'] at h
  have hCE : ∀ c ∈ C, c ∈ E := by
    intro c hc
    by_contra hcE
    haveI : IsClosed (E : Set V) := Submodule.closed_of_finiteDimensional E
    let φ : V →ₗ[ℝ] V ⧸ E := E.mkQ
    have hφ : ∀ x, φ x = Submodule.Quotient.mk x := fun x => rfl
    have hck : ∀ k, (⇑f)^[k] c ∈ C := by
      intro k
      induction k with
      | zero => exact hc
      | succ k ih => rw [Function.iterate_succ_apply']; exact hCinv _ ih
    have hne : ∀ k, φ ((⇑f)^[k] c) ≠ 0 := by
      intro k h
      rw [hφ, Submodule.Quotient.mk_eq_zero] at h
      exact hcE (hiter k c h)
    have hnorm : Tendsto (fun k => ‖φ ((⇑f)^[k] c)‖) atTop (𝓝 0) := by
      refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) (tendsto_norm_zero.comp (hlim c))
      exact Submodule.Quotient.norm_mk_le E _
    have hpos : ∀ k, 0 < ‖φ ((⇑f)^[k] c)‖ := fun k => norm_pos_iff.2 (hne k)
    set u : ℕ → V ⧸ E := fun k => (‖φ ((⇑f)^[k] c)‖)⁻¹ • φ ((⇑f)^[k] c) with hu
    have hu1 : ∀ k, ‖u k‖ = 1 := by
      intro k
      rw [hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hpos k).ne']
    haveI : ProperSpace (V ⧸ E) := FiniteDimensional.proper ℝ (V ⧸ E)
    obtain ⟨u0, hu0, ψ, hψ, hψlim⟩ := (isCompact_sphere (0 : V ⧸ E) 1).tendsto_subseq
      (fun k => mem_sphere_zero_iff_norm.2 (hu1 k))
    have hu0n : ‖u0‖ = 1 := mem_sphere_zero_iff_norm.1 hu0
    obtain ⟨ũ, rfl⟩ := Submodule.Quotient.mk_surjective E u0
    have hline : ∀ t : ℝ, t • ũ ∈ C := by
      intro t
      set c' : ℕ → V := fun j => (⇑f)^[ψ j] c with hc'
      set r : ℕ → ℝ := fun j => ‖φ (c' j)‖ with hr
      have hr0 : Tendsto r atTop (𝓝 0) := hnorm.comp hψ.tendsto_atTop
      have hrpos : ∀ j, 0 < r j := fun j => hpos _
      set m : ℕ → ℤ := fun j => ⌊t / r j⌋ with hm
      have hmr : ∀ j, |(m j : ℝ) * r j - t| ≤ r j := by
        intro j
        have h1 : (m j : ℝ) ≤ t / r j := Int.floor_le _
        have h2 : t / r j < m j + 1 := Int.lt_floor_add_one _
        have h3 : (m j : ℝ) * r j ≤ t := by
          have := mul_le_mul_of_nonneg_right h1 (hrpos j).le
          rwa [div_mul_cancel₀ _ (hrpos j).ne'] at this
        have h4 : t < ((m j : ℝ) + 1) * r j := by
          have := mul_lt_mul_of_pos_right h2 (hrpos j)
          rwa [div_mul_cancel₀ _ (hrpos j).ne'] at this
        rw [abs_le]
        constructor <;> nlinarith
      have hmr0 : Tendsto (fun j => (m j : ℝ) * r j) atTop (𝓝 t) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero (fun j => norm_nonneg _) (fun j => ?_) hr0
        simpa [Real.norm_eq_abs] using hmr j
      -- the classes of the multiples converge to `t • u0`
      have hcls : Tendsto (fun j => (m j : ℝ) • φ (c' j)) atTop
          (𝓝 (t • (Submodule.Quotient.mk ũ : V ⧸ E))) := by
        have heq : ∀ j, (m j : ℝ) • φ (c' j) = ((m j : ℝ) * r j) • u (ψ j) := by
          intro j
          have h0 : u (ψ j) = (r j)⁻¹ • φ (c' j) := rfl
          rw [h0, smul_smul, mul_assoc, mul_inv_cancel₀ (hrpos j).ne', mul_one]
        simp_rw [heq]
        exact hmr0.smul hψlim
      -- lift the convergence to `V` modulo `E`
      have hdiff : Tendsto (fun j => ‖φ ((m j : ℝ) • c' j - t • ũ)‖) atTop (𝓝 0) := by
        have := (hcls.sub_const (t • (Submodule.Quotient.mk ũ : V ⧸ E)))
        have h2 := (tendsto_norm_zero.comp (by simpa using this) :
          Tendsto (fun j => ‖(m j : ℝ) • φ (c' j) - t • (Submodule.Quotient.mk ũ : V ⧸ E)‖)
            atTop (𝓝 0))
        refine h2.congr (fun j => ?_)
        rw [map_sub, map_smul, map_smul]
        rfl
      have hex : ∀ j : ℕ, ∃ e' : V, (Submodule.Quotient.mk e' : V ⧸ E) =
          φ ((m j : ℝ) • c' j - t • ũ) ∧
          ‖e'‖ < ‖φ ((m j : ℝ) • c' j - t • ũ)‖ + ((j : ℝ) + 1)⁻¹ := by
        intro j
        obtain ⟨e', he', hn⟩ := Submodule.Quotient.norm_mk_lt
          (φ ((m j : ℝ) • c' j - t • ũ)) (show (0 : ℝ) < ((j : ℝ) + 1)⁻¹ by positivity)
        exact ⟨e', he', hn⟩
      choose e' he'1 he'2 using hex
      have he'lim : Tendsto e' atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero (fun j => norm_nonneg _) (fun j => (he'2 j).le) ?_
        have h3 : Tendsto (fun j : ℕ => ((j : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
        simpa using hdiff.add h3
      -- the corrected multiples lie in `C` and converge to `t • ũ`
      have hy : ∀ j, t • ũ + e' j ∈ C := by
        intro j
        have h5 : ((m j : ℝ) • c' j - t • ũ) - e' j ∈ E := by
          rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub]
          exact sub_eq_zero.2 (he'1 j).symm
        have h6 : (m j : ℝ) • c' j ∈ C := by
          have h8 : (m j : ℝ) • c' j = (m j) • c' j := Int.cast_smul_eq_zsmul ℝ _ _
          rw [h8]
          exact C.zsmul_mem (hck _) _
        have h7 : t • ũ + e' j = (m j : ℝ) • c' j - (((m j : ℝ) • c' j - t • ũ) - e' j) := by abel
        rw [h7]
        exact C.sub_mem h6 (hEC _ h5)
      have hylim : Tendsto (fun j => t • ũ + e' j) atTop (𝓝 (t • ũ)) := by
        simpa using (tendsto_const_nhds (x := t • ũ)).add he'lim
      exact hCclosed.mem_of_tendsto hylim (Eventually.of_forall hy)
    have hũE : ũ ∈ E := fun t => hline t
    have : (Submodule.Quotient.mk ũ : V ⧸ E) = 0 := (Submodule.Quotient.mk_eq_zero E).2 hũE
    rw [this, norm_zero] at hu0n
    exact zero_ne_one hu0n
  have hspanE : Submodule.span ℝ (Λ : Set V) ≤ E :=
    Submodule.span_le.2 (fun x hx => hCE x (hΛC hx))
  rw [hspan] at hspanE
  have hall : ∀ x : V, x ∈ C := fun x => hEC x (hspanE (Submodule.mem_top))
  rw [← hCcl]
  exact Set.eq_univ_of_forall hall

end Foundations.Spectral.ContractingKronecker
