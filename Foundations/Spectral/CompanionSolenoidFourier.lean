import Foundations.Spectral.CompanionSolenoidCoordinates

/-! Compact topology and Fourier coordinates for the actual companion inverse
limit, uniformly in unit and non-unit matrices. No Parry hull is substituted
for this target, and no hull-conjugacy hypothesis is bundled here. -/
namespace Foundations.Spectral.CompanionSolenoid
open Foundations Topology
open scoped BigOperators
variable {n : ℕ}
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def Bonded (A : Matrix (Fin n) (Fin n) ℤ) : Set (ℕ → Torus n) :=
  {x | ∀ k, torusEnd A (x (k+1)) = x k}

def modelEquiv (A : Matrix (Fin n) (Fin n) ℤ) : Solenoid A ≃ Bonded A where
  toFun x := ⟨x.coord,x.bond⟩
  invFun x := ⟨x.val,x.property⟩
  left_inv := by intro x; cases x; rfl
  right_inv := by intro x; cases x; rfl

instance solenoidTopology (A : Matrix (Fin n) (Fin n) ℤ) : TopologicalSpace (Solenoid A) :=
  TopologicalSpace.induced (modelEquiv A) (inferInstanceAs (TopologicalSpace (Bonded A)))

def modelHomeomorph (A : Matrix (Fin n) (Fin n) ℤ) : Solenoid A ≃ₜ Bonded A where
  toEquiv := modelEquiv A
  continuous_toFun := continuous_induced_dom
  continuous_invFun := by
    apply continuous_induced_rng.mpr
    have he : (modelEquiv A) ∘ (modelEquiv A).invFun = (id : Bonded A → Bonded A) := by
      funext x
      exact (modelEquiv A).apply_symm_apply x
    rw [he]
    exact continuous_id

theorem torusEnd_continuous (A : Matrix (Fin n) (Fin n) ℤ) : Continuous (torusEnd A) := by
  unfold torusEnd
  fun_prop

theorem bonded_closed (A : Matrix (Fin n) (Fin n) ℤ) : IsClosed (Bonded A) := by
  simp only [Bonded,Set.setOf_forall]
  exact isClosed_iInter fun k => isClosed_eq
    ((torusEnd_continuous A).comp (continuous_apply (k+1))) (continuous_apply k)

instance solenoidCompact (A : Matrix (Fin n) (Fin n) ℤ) : CompactSpace (Solenoid A) := by
  haveI : CompactSpace (Bonded A) := isCompact_iff_compactSpace.mp (bonded_closed A).isCompact
  exact (modelHomeomorph A).symm.compactSpace

instance solenoidT2 (A : Matrix (Fin n) (Fin n) ℤ) : T2Space (Solenoid A) :=
  (modelHomeomorph A).symm.t2Space

theorem coord_continuous (A : Matrix (Fin n) (Fin n) ℤ) (k : ℕ) :
    Continuous (fun x : Solenoid A => x.coord k) :=
  (continuous_apply k).comp (continuous_subtype_val.comp (modelHomeomorph A).continuous)

noncomputable def characterContinuous (A : Matrix (Fin n) (Fin n) ℤ)
    (r : ℕ × (Fin n → ℤ)) : C(Solenoid A,ℂ) where
  toFun := character A r.1 r.2
  continuous_toFun := by
    unfold character phase
    apply (fourier 1).continuous.comp
    apply continuous_finset_sum
    intro i _
    have hc := (continuous_apply i).comp (coord_continuous A r.1)
    fun_prop

theorem character_lift (A : Matrix (Fin n) (Fin n) ℤ) (k t : ℕ)
    (m : Fin n → ℤ) (x : Solenoid A) :
    character A k m x = character A (k+t) ((A.transpose.mulVec)^[t] m) x := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [ih]
    unfold character
    rw [phase_refine]
    simp [Function.iterate_succ_apply',Nat.add_assoc]

theorem character_product (A : Matrix (Fin n) (Fin n) ℤ) (k l : ℕ)
    (m q : Fin n → ℤ) :
    characterContinuous A (k,m) * characterContinuous A (l,q) =
      characterContinuous A (k+l,(A.transpose.mulVec)^[l] m + (A.transpose.mulVec)^[k] q) := by
  ext x
  change character A k m x * character A l q x = _
  rw [character_lift A k l,character_lift A l k,Nat.add_comm l k]
  simp only [characterContinuous,character,phase,Pi.add_apply,add_zsmul,Finset.sum_add_distrib,
    fourier_apply,one_zsmul,AddCircle.toCircle_add,Circle.coe_mul,ContinuousMap.coe_mk]

theorem character_conjugate (A : Matrix (Fin n) (Fin n) ℤ) (r : ℕ × (Fin n → ℤ)) :
    star (characterContinuous A r) = characterContinuous A (r.1,-r.2) := by
  ext x
  change star (fourier 1 (phase A r.1 r.2 x)) = fourier 1 (phase A r.1 (-r.2) x)
  have he : phase A r.1 (-r.2) x = -phase A r.1 r.2 x := by simp [phase]
  rw [he]
  simp only [fourier_apply,one_zsmul,AddCircle.toCircle_neg,Circle.coe_inv_eq_conj]
  rfl

noncomputable def characterAlgebra (A : Matrix (Fin n) (Fin n) ℤ) :
    StarSubalgebra ℂ C(Solenoid A,ℂ) where
  toSubalgebra := Algebra.adjoin ℂ (Set.range (characterContinuous A))
  star_mem' := by
    change Algebra.adjoin ℂ (Set.range (characterContinuous A)) ≤
      star (Algebra.adjoin ℂ (Set.range (characterContinuous A)))
    apply Algebra.adjoin_le
    rintro f ⟨r,rfl⟩
    change star (characterContinuous A r) ∈ Algebra.adjoin ℂ (Set.range (characterContinuous A))
    rw [character_conjugate]
    exact Algebra.subset_adjoin ⟨_,rfl⟩

theorem characterAlgebra_separates (A : Matrix (Fin n) (Fin n) ℤ) :
    (characterAlgebra A).SeparatesPoints := by
  classical
  intro x y hxy
  have h : ∃ k m, character A k m x ≠ character A k m y := by
    by_contra hn
    push Not at hn
    exact hxy (characters_separate A x y hn)
  obtain ⟨k,m,hm⟩ := h
  exact ⟨_,⟨characterContinuous A (k,m),Algebra.subset_adjoin ⟨_,rfl⟩,rfl⟩,hm⟩

theorem characterAlgebra_dense (A : Matrix (Fin n) (Fin n) ℤ) :
    (characterAlgebra A).topologicalClosure = ⊤ :=
  ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _
    (characterAlgebra_separates A)

theorem characterAlgebra_span (A : Matrix (Fin n) (Fin n) ℤ) :
    (characterAlgebra A).toSubalgebra.toSubmodule =
      Submodule.span ℂ (Set.range (characterContinuous A)) := by
  apply Algebra.adjoin_eq_span_of_subset
  refine .trans (fun x => Submonoid.closure_induction (fun _ h => h) ?_ ?_) Submodule.subset_span
  · refine ⟨(0,0),?_⟩
    ext x
    simp [characterContinuous,character,phase]
  · rintro _ _ _ _ ⟨⟨k,m⟩,rfl⟩ ⟨⟨l,q⟩,rfl⟩
    exact ⟨_,(character_product A k l m q).symm⟩

theorem span_characters_dense (A : Matrix (Fin n) (Fin n) ℤ) :
    (Submodule.span ℂ (Set.range (characterContinuous A))).topologicalClosure = ⊤ := by
  rw [← characterAlgebra_span]
  exact congr_arg (Subalgebra.toSubmodule <| StarSubalgebra.toSubalgebra ·)
    (characterAlgebra_dense A)

instance solenoidMeasurable (A : Matrix (Fin n) (Fin n) ℤ) : MeasurableSpace (Solenoid A) :=
  borel (Solenoid A)

instance solenoidBorel (A : Matrix (Fin n) (Fin n) ℤ) : BorelSpace (Solenoid A) := ⟨rfl⟩

noncomputable def characterL2 (A : Matrix (Fin n) (Fin n) ℤ)
    (μ : MeasureTheory.Measure (Solenoid A)) [MeasureTheory.IsFiniteMeasure μ]
    (r : ℕ × (Fin n → ℤ)) : MeasureTheory.Lp ℂ 2 μ :=
  ContinuousMap.toLp 2 μ ℂ (characterContinuous A r)

/-- Actual Hilbert-space completeness of the target character coordinates,
for every finite weakly regular Borel measure, including normalized Haar. -/
theorem span_charactersL2_dense (A : Matrix (Fin n) (Fin n) ℤ)
    (μ : MeasureTheory.Measure (Solenoid A)) [MeasureTheory.IsFiniteMeasure μ] [μ.WeaklyRegular] :
      (Submodule.span ℂ (Set.range (characterL2 A μ))).topologicalClosure = ⊤ := by
  change (Submodule.span ℂ (Set.range (fun r => ContinuousMap.toLp 2 μ ℂ
    (characterContinuous A r)))).topologicalClosure = ⊤
  simpa only [Submodule.map_span,ContinuousLinearMap.coe_coe,← Set.range_comp,
    Function.comp_def] using
    (ContinuousMap.toLp_denseRange ℂ μ ℂ (p := 2) (by simp)).topologicalClosure_map_submodule
      (span_characters_dense A)

end Foundations.Spectral.CompanionSolenoid
