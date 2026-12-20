import Implementation.Substitutions.SourceAddressInformation

/-! Exact finite return-block conditioning for every source. Blocks retain
ALL occurrence indices. This is conditioning on returns, not an assertion
that the unconditioned address process is iid or that NC creates entropy. -/
namespace Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge

open MeasureTheory Foundations.Substitutions Foundations.WordSubstitution

def SourceReturnBlock (p : SourceData) (root : Fin p.N) (n : ℕ) :=
  { data : (Fin (n+1) → Fin p.N) × (Fin n → pE p) //
    data.1 0 = root ∧ data.1 (Fin.last n) = root ∧
    ∀ k : Fin n, pletter p (data.2 k) = data.1 k.castSucc ∧
      pparent p (data.2 k) = data.1 k.succ }

noncomputable instance (p : SourceData) (root : Fin p.N) (n : ℕ) :
    Fintype (SourceReturnBlock p root n) := by
  classical
  unfold SourceReturnBlock
  infer_instance

noncomputable def sourceReturnBlockWeight (p : SourceData) (μ : Measure (PT p))
    {root : Fin p.N} {n : ℕ} (w : SourceReturnBlock p root n) : ℝ :=
  ∏ k : Fin n, (sourceAddressProbability p μ (w.val.2 k)).toReal

/-- A finite path version of the existing natural-index probability law. -/
theorem sourceAddress_fin_path_probability (p : SourceData)
    (μ : Measure (PT p)) [μ.IsAddHaarMeasure]
    (primitive : ∃ k : ℕ, ∀ a b, b ∈ Foundations.WordSubstitution.substituteIterate p.sigma k a)
    (n : ℕ) (b : Fin (n+1) → Fin p.N) (e : Fin n → pE p)
    (legal : ∀ k, pletter p (e k) = b k.castSucc ∧ pparent p (e k) = b k.succ) :
    (∏ k, (sourceAddressProbability p μ (e k)).toReal) =
      (p.domain.β⁻¹)^n * p.perronData.omega (b (Fin.last n)) /
        p.perronData.omega (b 0) := by
  induction n with
  | zero => simp [(p.perronData.omega_pos (b 0)).ne']
  | succ n ih =>
    rw [Fin.prod_univ_castSucc]
    have firstPart := ih (fun k => b k.castSucc) (fun k => e k.castSucc)
      (fun k => legal k.castSucc)
    rw [firstPart, sourceAddressProbability_perron p μ primitive,
      (legal (Fin.last n)).1, (legal (Fin.last n)).2, pow_succ]
    simp only [Fin.castSucc_zero, Fin.succ_last]
    field_simp [(p.perronData.omega_pos (b 0)).ne',
      (p.perronData.omega_pos (b (Fin.last n).castSucc)).ne']

theorem sourceReturnBlockWeight_eq (p : SourceData) (μ : Measure (PT p))
    [μ.IsAddHaarMeasure]
    (primitive : ∃ k : ℕ, ∀ a b, b ∈ Foundations.WordSubstitution.substituteIterate p.sigma k a)
    {root : Fin p.N} {n : ℕ} (w : SourceReturnBlock p root n) :
    sourceReturnBlockWeight p μ w = (p.domain.β⁻¹)^n := by
  unfold sourceReturnBlockWeight
  rw [sourceAddress_fin_path_probability p μ primitive n w.val.1 w.val.2 w.property.2.2,
    w.property.1, w.property.2.1]
  exact mul_div_cancel_right₀ _ (p.perronData.omega_pos root).ne'

noncomputable def sourceReturnBlockMass (p : SourceData) (μ : Measure (PT p))
    (root : Fin p.N) (n : ℕ) : ℝ :=
  ∑ w : SourceReturnBlock p root n, sourceReturnBlockWeight p μ w

theorem sourceReturnBlockMass_eq (p : SourceData) (μ : Measure (PT p))
    [μ.IsAddHaarMeasure]
    (primitive : ∃ k : ℕ, ∀ a b, b ∈ Foundations.WordSubstitution.substituteIterate p.sigma k a)
    (root : Fin p.N) (n : ℕ) :
    sourceReturnBlockMass p μ root n =
      Fintype.card (SourceReturnBlock p root n) * (p.domain.β⁻¹)^n := by
  simp [sourceReturnBlockMass, sourceReturnBlockWeight_eq p μ primitive]

/-- Conditioning on the COMPLETE return event is uniform on its actual
indexed paths. No selected occurrence or source family is suppressed. -/
theorem sourceReturnBlock_conditional_uniform (p : SourceData) (μ : Measure (PT p))
    [μ.IsAddHaarMeasure]
    (primitive : ∃ k : ℕ, ∀ a b, b ∈ Foundations.WordSubstitution.substituteIterate p.sigma k a)
    {root : Fin p.N} {n : ℕ} (w : SourceReturnBlock p root n) :
    sourceReturnBlockWeight p μ w / sourceReturnBlockMass p μ root n =
      (Fintype.card (SourceReturnBlock p root n) : ℝ)⁻¹ := by
  rw [sourceReturnBlockWeight_eq p μ primitive, sourceReturnBlockMass_eq p μ primitive]
  have beta : p.domain.β ≠ 0 := (lt_trans zero_lt_one p.domain.one_lt).ne'
  have card : (Fintype.card (SourceReturnBlock p root n) : ℝ) ≠ 0 := by
    have : Nonempty (SourceReturnBlock p root n) := ⟨w⟩
    exact_mod_cast Fintype.card_ne_zero
  field_simp

/-- The finite joint law obtained by requiring a return at every block
boundary factors exactly. This does not identify it with the original
UNCONDITIONED law. The denominator retains the cost of all return events. -/
theorem sourceReturnBlock_joint_factorization (p : SourceData) (μ : Measure (PT p))
    [μ.IsAddHaarMeasure]
    (primitive : ∃ k : ℕ, ∀ a b, b ∈ Foundations.WordSubstitution.substituteIterate p.sigma k a)
    {root : Fin p.N} {n m : ℕ} (blocks : Fin m → SourceReturnBlock p root n) :
    (∏ i, sourceReturnBlockWeight p μ (blocks i)) /
        (sourceReturnBlockMass p μ root n)^m =
      ((Fintype.card (SourceReturnBlock p root n) : ℝ)⁻¹)^m := by
  calc
    _ = ∏ i, sourceReturnBlockWeight p μ (blocks i) /
        sourceReturnBlockMass p μ root n := by
      rw [Finset.prod_div_distrib]
      simp
    _ = _ := by simp [sourceReturnBlock_conditional_uniform p μ primitive]

/-- The exact price of return conditioning. This term must not be erased
when comparing the source walk with independently sampled return blocks. -/
theorem sourceReturnBlock_conditioning_cost (p : SourceData) (μ : Measure (PT p))
    [μ.IsAddHaarMeasure]
    (primitive : ∃ k : ℕ, ∀ a b, b ∈ Foundations.WordSubstitution.substituteIterate p.sigma k a)
    {root : Fin p.N} {n : ℕ} (w : SourceReturnBlock p root n) :
    -Real.log (sourceReturnBlockMass p μ root n) =
      (n : ℝ)*Real.log p.domain.β -
        Real.log (Fintype.card (SourceReturnBlock p root n)) := by
  have : Nonempty (SourceReturnBlock p root n) := ⟨w⟩
  have card : (Fintype.card (SourceReturnBlock p root n) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have beta : p.domain.β ≠ 0 := (lt_trans zero_lt_one p.domain.one_lt).ne'
  rw [sourceReturnBlockMass_eq p μ primitive, Real.log_mul card
    (pow_ne_zero n (inv_ne_zero beta)), Real.log_pow, Real.log_inv]
  ring

end Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge
