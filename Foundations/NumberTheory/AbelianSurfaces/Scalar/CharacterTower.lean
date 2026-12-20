/- Ravel Project, various models
The detection argument from NakaishiStrict_v127_candidate,
TrackFT_NonstationaryCharacterTower, with varying quotient modules.
Here the bonding maps and compatible readings are constructed from
the integral character relations of cor:native-old-character-comparison. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.OldCharacters

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.OldCharacters
variable {H R M : Type} [Group H] [CommRing R] [AddCommGroup M] [Module R M]
    {p : ℕ} [Fact p.Prime]
    (ρ : H →* Module.End R M) (χ ψ : H →* R) (I : Ideal R)

theorem deeper (k : ℕ) :
    reduced ρ χ (I^(k+1)) ≤ reduced ρ χ I := by
  have h : I^(k+1) ≤ I := Ideal.pow_le_self (Nat.succ_ne_zero k)
  exact sup_le_sup le_rfl (Submodule.smul_mono h le_rfl)

theorem forget_le (h : IsPGroup p H) [CharP (R ⧸ I) p] [IsReduced (R ⧸ I)] (k : ℕ) :
    reduced ρ χ (I^(k+1)) ≤ reduced ρ ψ I :=
  (deeper ρ χ I k).trans (common_reduction h ρ χ ψ I).le

def forget (h : IsPGroup p H) [CharP (R ⧸ I) p] [IsReduced (R ⧸ I)] (k : ℕ) :
    (M ⧸ reduced ρ χ (I^(k+1))) →ₗ[R] M ⧸ reduced ρ ψ I :=
  (reduced ρ χ (I^(k+1))).mapQ _ LinearMap.id (forget_le ρ χ ψ I h k)

theorem forget_action (h : IsPGroup p H) [CharP (R ⧸ I) p] [IsReduced (R ⧸ I)]
    (k : ℕ) (T : Module.End R M) (comm : ∀ g, Commute T (ρ g))
    (x : M ⧸ reduced ρ χ (I^(k+1))) :
    forget ρ χ ψ I h k (action ρ χ (I^(k+1)) T comm x) =
      action ρ ψ I T comm (forget ρ χ ψ I h k x) := by
  induction x using Submodule.Quotient.induction_on with
  | _ x => simp only [forget,action,Submodule.mapQ_apply,LinearMap.id_apply]

/-- One explicit witness at the trivial character and residue level
serves simultaneously for all integral characters and every higher jet. -/
theorem same_witness (h : IsPGroup p H) [CharP (R ⧸ I) p] [IsReduced (R ⧸ I)]
    (x : M) (detected : x ∉ reduced ρ 1 I) (k : ℕ) :
    (reduced ρ χ (I^(k+1))).mkQ x ≠ 0 := by
  intro ez
  apply detected
  refine (forget_le ρ χ 1 I h k) ?_
  exact (Submodule.Quotient.mk_eq_zero (reduced ρ χ (I^(k+1)))).mp ez

theorem simultaneous_witness [Module.Finite R M] (h : IsPGroup p H)
    [CharP (R ⧸ I) p] [IsReduced (R ⧸ I)] (jac : I ≤ Ideal.jacobson ⊥)
    (live : Nontrivial (M ⧸ relations ρ ψ)) :
    ∃ x : M, ∀ χ : H →* R, ∀ k : ℕ, (reduced ρ χ (I^(k+1))).mkQ x ≠ 0 := by
  have ht := (survives ρ 1 I jac).mp
    ((simultaneous_nonvanishing h ρ ψ 1 I jac).mp live)
  obtain ⟨x,hx⟩ := SetLike.exists_not_mem_of_ne_top _ ht
  exact ⟨x,fun χ k => same_witness ρ χ I h x hx k⟩
end Foundations.NumberTheory.AbelianSurfaces.Scalar.OldCharacters
