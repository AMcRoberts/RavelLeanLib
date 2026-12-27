import Foundations.Substitutions.Dynamics.SadicDegreeOne
import Foundations.Substitutions.Dynamics.LatticeNoTrap
import Foundations.Substitutions.Dynamics.SadicDynamicsB
import Foundations.Substitutions.Dynamics.SadicCanonicalContext

/-! # Theorem `thm:noTrap` for the products, with no premise

The PC closure (`LatticeNoTrap.no_pair_family`, the offset-agnostic core of
`NoRealTrap.no_real_trap`) applied to the product substitution `w̄ = directiveSubst F w`:
a trap type `o = (x, y, z)` gives the two lattice tiles `(x, 0)` and `(y, z)`, which form a free
family over the meeting interval `I(o)` because every coincident descendant pair would be a
coincident descendant type of `o` (`isDescOv_of_abs`), excluded by trap closure. -/

namespace PisotSpec.SadicCommonMatrix

open Matrix PisotSpec PisotSpec.Subst
open PisotSpec.ResetBranching PisotSpec.OrderedResidueSupport PisotSpec.NonunitReturnSeparation

namespace SadicGeomContext

variable {d : ℕ} [NeZero d] {F : CompatibleSubstFamily d} (ctx : SadicGeomContext d F)

include ctx in
/-- The incidence matrix of a compatible family has at least two letters. -/
lemma two_le_d : 2 ≤ d := by
  by_contra h
  have hd : d = 1 := by have := NeZero.pos d; omega
  subst hd
  have hv := ctx.hv_left 0
  simp only [Fin.sum_univ_one] at hv
  have hβ : F.beta = (F.mat 0 0 : ℝ) := by
    have := ctx.hv_pos 0
    field_simp at hv
    nlinarith [hv]
  have hdet : |F.mat.det| = 1 := F.unimodular
  rw [Matrix.det_unique] at hdet
  have : |(F.mat 0 0 : ℝ)| = 1 := by exact_mod_cast hdet
  have h1 := ctx.hβ
  rw [hβ] at h1
  have := le_abs_self (F.mat 0 0 : ℝ)
  linarith

/-- The product substitution has `ψ`-lengths: `v` is a left eigenvector of `M^L`. -/
lemma directiveSubst_lengths_v (w : List F.ι) (hw : 0 < w.length) :
    (directiveSubst F w hw).LengthVec (F.beta ^ w.length) ctx.v := by
  refine ⟨ctx.hv_pos, fun b => ?_⟩
  rw [directiveSubst_mat]
  have h := ctx.psi_mat_pow w.length (Pi.single b 1)
  have hcol : (F.mat ^ w.length) *ᵥ Pi.single b 1 = fun a => (F.mat ^ w.length) a b := by
    ext a; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have hs : psi ctx.v (Pi.single b 1) = ctx.v b := by simp [psi, Pi.single_apply]
  rw [hcol, hs] at h
  simp only [psi] at h
  rw [h]; ring

omit [NeZero d] in
lemma directiveSubst_iter (w : List F.ι) (hw : 0 < w.length) (m : ℕ) (a : Fin d) :
    (directiveSubst F w hw).iter m a = directiveWord F (wpow w m) a := by
  induction m generalizing a with
  | zero => simp [Subst.iter, wpow, directiveWord]
  | succ m ih =>
    rw [Subst.iter, ih, wpow, directiveWord_app]
    rfl

/-- **Theorem `thm:noTrap`** (no premise): along any nonempty word `w`, there is no nonempty finite
set of non-coincident overlap types closed under descent along `w̄`. -/
theorem no_trap_pc (w : List F.ι) (hw : w ≠ [])
    (A : Finset (OverlapType d)) (hA : A.Nonempty) (hov : ∀ o ∈ A, IsOverlapType ctx.v o)
    (hnc : ∀ o ∈ A, ¬ IsCoincidence o) (hcl : ∀ o ∈ A, ∀ c, ctx.IsDescOv w o c → c ∈ A) :
    False := by
  classical
  have hw' : 0 < w.length := List.length_pos_of_ne_nil hw
  set σ := directiveSubst F w hw'
  set L := w.length
  obtain ⟨⟨x, y, z⟩, ho⟩ := hA
  have hne : ((x, 0) : PisotSpec.ResetBranching.Tile d) ≠ (y, z) := by
    intro h
    exact hnc _ ho ⟨congrArg Prod.fst h, (congrArg Prod.snd h).symm⟩
  have hσpow : ∀ m, σ.mat ^ m = F.mat ^ (wpow w m).length := fun m => by
    rw [directiveSubst_mat, ← pow_mul, wpow_length, mul_comm]
  -- a coincident descendant pair of `(x, 0)` and `(y, z)` is impossible
  have key : ∀ m (A' B' : PisotSpec.ResetBranching.Tile d), Below σ m (x, 0) A' →
      Below σ m (y, z) B' → A'.2 = B'.2 → A'.1 = B'.1 → False := by
    intro m A' B' hA' hB' h2 h1
    obtain ⟨i, hi, rfl⟩ := hA'
    obtain ⟨j, hj, rfl⟩ := hB'
    have eU : σ.iter m x = directiveWord F (wpow w m) x := directiveSubst_iter w hw' m x
    have eV : σ.iter m y = directiveWord F (wpow w m) y := directiveSubst_iter w hw' m y
    change (σ.iter m x)[i] = (σ.iter m y)[j] at h1
    change σ.mat ^ m *ᵥ 0 + cut (σ.iter m x) i = σ.mat ^ m *ᵥ z + cut (σ.iter m y) j at h2
    have pU : (σ.iter m x).take i ++ [(σ.iter m x)[i]] <+: directiveWord F (wpow w m) x := by
      rw [← eU]
      have := List.take_prefix (i + 1) (σ.iter m x)
      rwa [List.take_succ_eq_append_getElem hi] at this
    have pV : (σ.iter m y).take j ++ [(σ.iter m y)[j]] <+: directiveWord F (wpow w m) y := by
      rw [← eV]
      have := List.take_prefix (j + 1) (σ.iter m y)
      rwa [List.take_succ_eq_append_getElem hj] at this
    set c : OverlapType d := ((σ.iter m x)[i], (σ.iter m y)[j],
      (F.mat ^ (wpow w m).length) *ᵥ z + ab ((σ.iter m y).take j) - ab ((σ.iter m x).take i))
      with hcdef
    have hc0 : c.2.2 = 0 := by
      show (F.mat ^ (wpow w m).length) *ᵥ z + ab ((σ.iter m y).take j) -
        ab ((σ.iter m x).take i) = 0
      rw [Matrix.mulVec_zero, zero_add, hσpow] at h2
      simp only [cut] at h2
      rw [h2]; abel
    have hcov : IsOverlapType ctx.v c := by
      have h00 : psi ctx.v c.2.2 = 0 := by rw [hc0]; simp [psi]
      exact ⟨by rw [h00]; linarith [ctx.hv_pos c.2.1], by rw [h00]; exact ctx.hv_pos c.1⟩
    have hd : ctx.IsDescOv (wpow w m) (x, y, z) c :=
      ctx.isDescOv_of_abs (wpow w m) (x, y, z) _ _ _ _ pU pV hcov
    exact hnc c (ctx.closed_wpow w (A : Set (OverlapType d)) hcl m _ ho c hd) ⟨h1, hc0⟩
  have hlohi := (ctx.meet_nonempty_iff (x, y, z)).mpr (hov _ ho)
  have Fam : Family σ (F.beta ^ L) ctx.v (fun a b => a = b) (ctx.meetLo (x, y, z))
      (ctx.meetHi (x, y, z)) {((x, 0) : PisotSpec.ResetBranching.Tile d), (y, z)} := by
    refine ⟨hlohi, ?_, ?_⟩
    · intro R hR
      rcases Finset.mem_insert.mp hR with rfl | hR
      · refine ⟨?_, ?_⟩
        · show observedLength ctx.v 0 ≤ _
          simp only [observedLength, Pi.zero_apply, Int.cast_zero, mul_zero, Finset.sum_const_zero]
          exact le_max_left _ _
        · show _ ≤ observedLength ctx.v 0 + ctx.v x
          simp only [observedLength, Pi.zero_apply, Int.cast_zero, mul_zero, Finset.sum_const_zero,
            zero_add]
          exact min_le_left _ _
      · rw [Finset.mem_singleton] at hR; subst hR
        exact ⟨le_max_right (0 : ℝ) (psi ctx.v z), min_le_right (ctx.v x) (psi ctx.v z + ctx.v y)⟩
    · intro R hR R' hR' hRR' m A' B' hA' hB' _ _ h2 h1
      rcases Finset.mem_insert.mp hR with rfl | hR <;>
        rcases Finset.mem_insert.mp hR' with rfl | hR'
      · exact hRR' rfl
      · rw [Finset.mem_singleton] at hR'; subst hR'
        exact key m A' B' hA' hB' h2 h1
      · rw [Finset.mem_singleton] at hR; subst hR
        exact key m B' A' hB' hA' h2.symm h1.symm
      · rw [Finset.mem_singleton] at hR hR'; subst hR hR'; exact hRR' rfl
  exact PisotSpec.LatticeNoTrap.no_pair_family ctx.two_le_d (directiveSubst_pisot F w hw')
    (PisotSpec.NoRealTrap.onlyLength_of_det (directiveSubst_pisot F w hw') (ctx.directiveSubst_lengths_v w hw') (directiveSubst_det_ne_zero F w hw')) (ctx.directiveSubst_lengths_v w hw') hne Fam

/-! ## Theorems A and B with no premise

`no_trap_pc` is exactly `NoTrapProducts`, the only input of the chain
`prop:UC → prop:growth → thm:A → thm:B` in `SadicTheoremsAB` / `SadicDynamicsB`. -/

/-- `thm:noTrap` for all products, from the PC closure. -/
theorem noTrapProducts : ctx.NoTrapProducts := fun w hw A hA hov hnc hcl =>
  ctx.no_trap_pc w hw A hA hov hnc hcl

open MeasureTheory

/-- **Theorem `thm:A`(1), volume form**: `A(σ) = 1` for every directive sequence. -/
theorem volumeA_eq_one' (σ : ℕ → F.ι) : ctx.volumeA σ = 1 :=
  ctx.volumeA_eq_one ctx.noTrapProducts σ

/-- **Theorem `thm:A`(1)**: `C_h(σ)` is a tiling of `H` for every height `h`. -/
theorem sadic_tiling (σ : ℕ → F.ι) (h : ℝ) :
    (∀ z : Fin d → ℝ, psiR ctx.v z = 0 → 1 ≤ ctx.multH σ h z) ∧
    (∀ (z : Fin d → ℝ) (R : ℝ), { p : (Fin d → ℤ) × Fin d | Gamma ctx.v h p.1 p.2 ∧
      ctx.normH (proj ctx.u ctx.v (zR p.1) - z) ≤ R }.Finite) ∧
    volume { y : Fin d → ℝ | ctx.multH σ h (proj ctx.u ctx.v y) ≠ 1 } = 0 :=
  ctx.tiling_of_no_trap ctx.noTrapProducts σ h

/-- **Theorem `thm:A`(2)**: the one-step set equation is measure-disjoint. -/
theorem sadic_setEq_measure_disjoint (σ : ℕ → F.ι) :
    (∀ i : Fin d, ctx.prismVol (rauzSubtile F σ ctx.u ctx.v ctx.normH i) =
      F.beta⁻¹ * ∑ j : Fin d, (F.mat i j : ℝ) *
        ctx.prismVol (rauzSubtile F (fun k => σ (1 + k)) ctx.u ctx.v ctx.normH j)) ∧
    (∀ (i : Fin d) (j₁ j₂ : Fin d) (p₁ p₂ : List (Fin d)),
      p₁ ++ [i] <+: (F.subst (σ 0)).iter 1 j₁ →
      p₂ ++ [i] <+: (F.subst (σ 0)).iter 1 j₂ →
      (j₁, p₁) ≠ (j₂, p₂) →
      ctx.prismVol
        (((fun w => MR F *ᵥ w + proj ctx.u ctx.v (zR (ab p₁))) ''
            rauzSubtile F (fun k => σ (1 + k)) ctx.u ctx.v ctx.normH j₁) ∩
         ((fun w => MR F *ᵥ w + proj ctx.u ctx.v (zR (ab p₂))) ''
            rauzSubtile F (fun k => σ (1 + k)) ctx.u ctx.v ctx.normH j₂)) = 0) :=
  ctx.subtile_setEq_measure_disjoint ctx.noTrapProducts σ

/-- **Theorem `thm:A`(2)**: `Leb(R_σ(i)) / ‖v‖ = u_i / ⟨v, u⟩`. -/
theorem sadic_subtile_volume (σ : ℕ → F.ι) (i : Fin d) :
    ctx.prismVol (rauzSubtile F σ ctx.u ctx.v ctx.normH i) =
      ctx.u i / (∑ j : Fin d, ctx.v j * ctx.u j) :=
  ctx.subtile_prismVol_eq ctx.noTrapProducts σ i

/-- **Theorem `thm:A`(3)**: every subtile has positive measure. -/
theorem sadic_subtile_volume_pos (σ : ℕ → F.ι) (i : Fin d) :
    0 < ctx.prismVol (rauzSubtile F σ ctx.u ctx.v ctx.normH i) :=
  ctx.subtile_prismVol_pos ctx.noTrapProducts σ i

/-- **Theorem `thm:A`(3)**: distinct subtiles are measure-disjoint. -/
theorem sadic_subtiles_disjoint (σ : ℕ → F.ι) {i j : Fin d} (hij : i ≠ j) :
    ctx.prismVol (rauzSubtile F σ ctx.u ctx.v ctx.normH i ∩
      rauzSubtile F σ ctx.u ctx.v ctx.normH j) = 0 :=
  ctx.subtile_pair_measure_disjoint ctx.noTrapProducts σ hij

/-- **Theorem `thm:A`(3)**: the Rauzy domain exchange `R(i) ↦ R(i) + π e_i`. -/
theorem sadic_domain_exchange (σ : ℕ → F.ι) :
    ((⋃ i : Fin d, (fun z => z + proj ctx.u ctx.v (zR (Pi.single i 1))) ''
      rauzSubtile F σ ctx.u ctx.v ctx.normH i) =
      ⋃ i : Fin d, rauzSubtile F σ ctx.u ctx.v ctx.normH i) ∧
    (∀ {i j : Fin d}, i ≠ j →
      ctx.prismVol
        (((fun z => z + proj ctx.u ctx.v (zR (Pi.single i 1))) ''
          rauzSubtile F σ ctx.u ctx.v ctx.normH i) ∩
         ((fun z => z + proj ctx.u ctx.v (zR (Pi.single j 1))) ''
          rauzSubtile F σ ctx.u ctx.v ctx.normH j)) = 0) :=
  ctx.rauz_domain_exchange ctx.noTrapProducts σ

/-- **Theorem `thm:A`(3)**: `R_σ + Λ` covers `H`, `Λ = π(ℤ^d ∩ 1^⊥)`. -/
theorem sadic_fundamental_domain_cover (σ : ℕ → F.ι) {z : Fin d → ℝ} (hz : psiR ctx.v z = 0) :
    ∃ x : Fin d → ℤ, (∑ r : Fin d, x r = 0) ∧
      z - proj ctx.u ctx.v (zR x) ∈ ⋃ i : Fin d, rauzSubtile F σ ctx.u ctx.v ctx.normH i :=
  ctx.rauz_fundamental_domain_cover ctx.noTrapProducts σ hz

/-- **Theorem `thm:B`** (summary as formalized in `SadicDynamicsB`): domain exchange, total volume,
fundamental-domain covering, and uniform balancedness. -/
theorem sadic_theorem_B (σ : ℕ → F.ι) :
    ((⋃ i : Fin d, (fun z => z + proj ctx.u ctx.v (zR (Pi.single i 1))) ''
      rauzSubtile F σ ctx.u ctx.v ctx.normH i) =
      ⋃ i : Fin d, rauzSubtile F σ ctx.u ctx.v ctx.normH i) ∧
    (ctx.prismVol (⋃ i : Fin d, rauzSubtile F σ ctx.u ctx.v ctx.normH i) =
      (∑ i : Fin d, ctx.u i) / (∑ j : Fin d, ctx.v j * ctx.u j)) ∧
    (∀ z : Fin d → ℝ, psiR ctx.v z = 0 →
      ∃ x : Fin d → ℤ, (∑ r : Fin d, x r = 0) ∧
        z - proj ctx.u ctx.v (zR x) ∈ ⋃ i : Fin d, rauzSubtile F σ ctx.u ctx.v ctx.normH i) ∧
    (∃ C : ℝ, ∀ (x y : List (Fin d)), InLang F σ x → InLang F σ y →
      x.length = y.length → ∀ i : Fin d, |(x.count i : ℝ) - (y.count i : ℝ)| ≤ C) :=
  ctx.sadic_theorem_B_summary ctx.noTrapProducts σ

end SadicGeomContext

/-! ## Theorems A and B for a compatible family

Stated for the family `F` alone, at its canonical geometric context `canonicalCtx F`
(`v = F.ell`, `u` the right Perron vector, the adapted norm of the Pisot contraction on `H`). -/

section Family

variable {d : ℕ} [NeZero d] (F : CompatibleSubstFamily d)

open MeasureTheory

/-- **Theorem `thm:noTrap`** for every product of the family. -/
theorem sadic_noTrap : (canonicalCtx F).NoTrapProducts := (canonicalCtx F).noTrapProducts

/-- **Theorem `thm:A`(1), volume form**: `A(σ) = 1` for every directive sequence. -/
theorem sadic_volume_eq_one (σ : ℕ → F.ι) : (canonicalCtx F).volumeA σ = 1 :=
  (canonicalCtx F).volumeA_eq_one' σ

/-- **Theorem `thm:A`(1)**: `C_h(σ)` is a tiling of `H` for every height `h`. -/
theorem sadic_is_tiling (σ : ℕ → F.ι) (h : ℝ) :
    (∀ z : Fin d → ℝ, psiR (canonicalCtx F).v z = 0 → 1 ≤ (canonicalCtx F).multH σ h z) ∧
    (∀ (z : Fin d → ℝ) (R : ℝ), { p : (Fin d → ℤ) × Fin d | Gamma (canonicalCtx F).v h p.1 p.2 ∧
      (canonicalCtx F).normH (proj (canonicalCtx F).u (canonicalCtx F).v (SadicGeomContext.zR p.1) - z) ≤ R }.Finite) ∧
    volume { y : Fin d → ℝ |
      (canonicalCtx F).multH σ h (proj (canonicalCtx F).u (canonicalCtx F).v y) ≠ 1 } = 0 :=
  (canonicalCtx F).sadic_tiling σ h

/-- **Theorem `thm:A`(2)**: `Leb(R_σ(i)) / ‖v‖ = u_i / ⟨v, u⟩`. -/
theorem sadic_subtile_measure (σ : ℕ → F.ι) (i : Fin d) :
    (canonicalCtx F).prismVol
        (rauzSubtile F σ (canonicalCtx F).u (canonicalCtx F).v (canonicalCtx F).normH i) =
      (canonicalCtx F).u i / (∑ j : Fin d, (canonicalCtx F).v j * (canonicalCtx F).u j) :=
  (canonicalCtx F).sadic_subtile_volume σ i

/-- **Theorem `thm:A`(3)**: distinct subtiles are measure-disjoint. -/
theorem sadic_subtiles_measure_disjoint (σ : ℕ → F.ι) {i j : Fin d} (hij : i ≠ j) :
    (canonicalCtx F).prismVol
        (rauzSubtile F σ (canonicalCtx F).u (canonicalCtx F).v (canonicalCtx F).normH i ∩
         rauzSubtile F σ (canonicalCtx F).u (canonicalCtx F).v (canonicalCtx F).normH j) = 0 :=
  (canonicalCtx F).sadic_subtiles_disjoint σ hij

/-- **Theorem `thm:A`(3)**: `R_σ + Λ` covers `H`. -/
theorem sadic_fundamental_domain (σ : ℕ → F.ι) {z : Fin d → ℝ} (hz : psiR (canonicalCtx F).v z = 0) :
    ∃ x : Fin d → ℤ, (∑ r : Fin d, x r = 0) ∧
      z - proj (canonicalCtx F).u (canonicalCtx F).v (SadicGeomContext.zR x) ∈
        ⋃ i : Fin d, rauzSubtile F σ (canonicalCtx F).u (canonicalCtx F).v (canonicalCtx F).normH i :=
  (canonicalCtx F).sadic_fundamental_domain_cover σ hz

/-- **Theorem `thm:B`** (as formalized in `SadicDynamicsB`). -/
theorem sadic_dynamics (σ : ℕ → F.ι) :
    ((⋃ i : Fin d, (fun z => z + proj (canonicalCtx F).u (canonicalCtx F).v (SadicGeomContext.zR (Pi.single i 1))) ''
      rauzSubtile F σ (canonicalCtx F).u (canonicalCtx F).v (canonicalCtx F).normH i) =
      ⋃ i : Fin d, rauzSubtile F σ (canonicalCtx F).u (canonicalCtx F).v (canonicalCtx F).normH i) ∧
    ((canonicalCtx F).prismVol
        (⋃ i : Fin d, rauzSubtile F σ (canonicalCtx F).u (canonicalCtx F).v (canonicalCtx F).normH i) =
      (∑ i : Fin d, (canonicalCtx F).u i) /
        (∑ j : Fin d, (canonicalCtx F).v j * (canonicalCtx F).u j)) ∧
    (∀ z : Fin d → ℝ, psiR (canonicalCtx F).v z = 0 →
      ∃ x : Fin d → ℤ, (∑ r : Fin d, x r = 0) ∧
        z - proj (canonicalCtx F).u (canonicalCtx F).v (SadicGeomContext.zR x) ∈
          ⋃ i : Fin d, rauzSubtile F σ (canonicalCtx F).u (canonicalCtx F).v (canonicalCtx F).normH i) ∧
    (∃ C : ℝ, ∀ (x y : List (Fin d)), SadicGeomContext.InLang F σ x → SadicGeomContext.InLang F σ y →
      x.length = y.length → ∀ i : Fin d, |(x.count i : ℝ) - (y.count i : ℝ)| ≤ C) :=
  (canonicalCtx F).sadic_theorem_B σ

end Family

end PisotSpec.SadicCommonMatrix
