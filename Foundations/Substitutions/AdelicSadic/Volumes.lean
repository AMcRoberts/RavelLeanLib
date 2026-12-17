/- Ravel Project, various models
Normalized volumes and disjointness of every occurrence-indexed refinement.
The union argument follows the project proof of Dan Rust and Claude, A(2). -/
import Foundations.Substitutions.AdelicSadic.Sizes
namespace PisotSpec.AdelicSadic.SadicGeomContext
open Matrix MeasureTheory Filter Topology Subst
open scoped ENNReal
noncomputable section
attribute [local instance] discrete_residue
variable {d : ℕ} [NeZero d] {F : Family d} (ctx : SadicGeomContext d F)
local notation "E" => Ambient F.mat
local notation "law" => adelicVolume F.mat F.nonsingular

omit [NeZero d] in
private lemma volume_inter_eq_zero_of_union_eq_sum {α : Type*} [Fintype α] [DecidableEq α]
    {G : Type*} [MeasurableSpace G] (μ : Measure G) {S : α → Set G} (hmeas : ∀ a, MeasurableSet (S a))
    (hfin : ∀ a, μ (S a) ≠ ⊤)
    (heq : μ (⋃ a, S a) = ∑ a, μ (S a))
    {a₁ a₂ : α} (hne : a₁ ≠ a₂) :
    μ (S a₁ ∩ S a₂) = 0 := by
  have hunion_le : μ (⋃ a, S a) ≤ μ (S a₁ ∪ S a₂) +
      ∑ a ∈ (Finset.univ.erase a₁).erase a₂, μ (S a) := by
    have hcov : (⋃ a, S a) ⊆ (S a₁ ∪ S a₂) ∪ ⋃ a ∈ (Finset.univ.erase a₁).erase a₂, S a := by
      intro w hw
      simp only [Set.mem_iUnion, Set.mem_union, Finset.mem_erase, Finset.mem_univ, and_true] at hw ⊢
      obtain ⟨a, ha⟩ := hw
      by_cases h1 : a = a₁
      · left; left; rwa [← h1]
      · by_cases h2 : a = a₂
        · left; right; rwa [← h2]
        · right; exact ⟨a, ⟨h2, h1⟩, ha⟩
    exact (MeasureTheory.measure_mono hcov).trans
      ((MeasureTheory.measure_union_le _ _).trans
        (add_le_add_right (MeasureTheory.measure_biUnion_finset_le ((Finset.univ.erase a₁).erase a₂) S)
          (μ (S a₁ ∪ S a₂))))
  have hsplit_sum : ∑ a : α, μ (S a) =
      (μ (S a₁) + μ (S a₂)) +
        ∑ a ∈ (Finset.univ.erase a₁).erase a₂, μ (S a) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₁)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ a₂⟩)]
    ring
  rw [heq, hsplit_sum] at hunion_le
  have hsum_fin : (∑ a ∈ (Finset.univ.erase a₁).erase a₂, μ (S a)) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun a _ => hfin a
  have h12 : μ (S a₁) + μ (S a₂) ≤ μ (S a₁ ∪ S a₂) :=
    ENNReal.le_of_add_le_add_right hsum_fin hunion_le
  have hui := MeasureTheory.measure_union_add_inter (μ := μ) (S a₁) (hmeas a₂)
  have hfin12 : μ (S a₁ ∪ S a₂) ≠ ⊤ :=
    (lt_of_le_of_lt (MeasureTheory.measure_union_le _ _)
      (ENNReal.add_lt_top.mpr ⟨(hfin a₁).lt_top, (hfin a₂).lt_top⟩)).ne
  have : μ (S a₁ ∩ S a₂) ≤ 0 :=
    (ENNReal.add_le_add_iff_left hfin12).mp (by rw [hui, add_zero]; exact h12)
  exact le_antisymm this bot_le

theorem fragments_disjoint (hd : 2 ≤ d) (hv : ctx.v = F.ell) (σ : ℕ → F.ι)
    (n : ℕ) (i : Fin d) {r t : Occ F σ n} (ne : r ≠ t) :
    (law) (ctx.prism (ctx.fragment σ n i r ∩ ctx.fragment σ n i t) 0 1) = 0 := by
  classical
  have := internal_sc F.mat F.nonsingular
  let S (o) := ctx.prism (ctx.fragment σ n i o) 0 1
  have ms (o) : MeasurableSet (S o) :=
    ctx.prism_measurable (ctx.fragment_compact σ n i o).measurableSet _ _
  have fin (o) : (law) (S o) ≠ ⊤ := ctx.prism_finite (ctx.fragment_compact σ n i o)
  have e : ⋃ o, S o = ctx.prism (ctx.subtile σ i) 0 1 := by
    rw [ctx.fragments σ n i]
    ext x
    simp only [S,prism,Set.mem_ofPred_eq,Set.mem_iUnion]
    aesop
  have eq : (law) (⋃ o, S o) = ∑ o, (law) (S o) := by
    rw [e]
    apply (ENNReal.toReal_eq_toReal_iff'
      (ctx.prism_finite (ctx.compact_subtile σ i)) (ENNReal.sum_ne_top.mpr fun o _ => fin o)).mp
    rw [ENNReal.toReal_sum (fun o _ => fin o)]
    change ctx.sizes σ i = ∑ o, ctx.area (ctx.fragment σ n i o)
    rw [ctx.sum_fragments,ctx.sizes_relation hd hv σ n]
    rfl
  have q := volume_inter_eq_zero_of_union_eq_sum (law) ms fin eq ne
  refine measure_mono_null ?_ q
  intro x h
  exact ⟨⟨h.1,h.2.1,h.2.2.1⟩,h.1,h.2.1,h.2.2.2⟩

theorem ubar_power (n : ℕ) :
    realPower F.mat n *ᵥ ctx.ubar = F.beta^n • ctx.ubar := by
  have one : realPower F.mat 1 *ᵥ ctx.u = F.beta • ctx.u := by
    rw [realPower,pow_one]
    exact funext ctx.hu_right
  induction n with
  | zero => simp [realPower]
  | succ n ih =>
    have e : realPower F.mat (n+1) = realPower F.mat 1 * realPower F.mat n := by
      unfold realPower; rw [pow_succ',map_mul,pow_one]
    rw [e,← mulVec_mulVec,ih,Matrix.mulVec_smul,ubar,Matrix.mulVec_smul,one,pow_succ]
    simp only [smul_smul]; congr 1; ring

theorem sizes_eq (hd : 2 ≤ d) (hv : ctx.v = F.ell) (σ : ℕ → F.ι) :
    ctx.sizes σ = ctx.ubar := by
  obtain ⟨B,hB⟩ := ctx.area_uniform
  have nonneg (ρ : ℕ → F.ι) (i) : 0 ≤ ctx.sizes ρ i := ctx.area_nonneg _
  have b : 0 ≤ B := (nonneg σ (Classical.arbitrary (Fin d))).trans (hB σ _)
  have upper (ρ : ℕ → F.ι) : ‖ctx.sizes ρ‖ ≤ B := by
    apply (pi_norm_le_iff_of_nonneg b).mpr
    intro i
    rw [Real.norm_of_nonneg (nonneg ρ i)]
    exact hB ρ i
  obtain ⟨C,hc,hC⟩ := ctx.hnorm_coercive
  obtain ⟨D,hd',hD⟩ := ctx.hnorm_upper
  have bound (n : ℕ) : ‖ctx.sizes σ - ctx.ubar‖ ≤
      C * (ctx.nu^n * (D * (B + ‖ctx.ubar‖))) := by
    let τ := fun k => σ (n+k)
    let z := ctx.sizes τ - ctx.ubar
    have h : psiR ctx.v z = 0 := by
      rw [show z = ctx.sizes τ - ctx.ubar from rfl,psiR_sub,ctx.psiR_ubar]
      exact sub_eq_zero.mpr (ctx.mean_one hd hv τ)
    have e : realPower F.mat n *ᵥ z = F.beta^n • (ctx.sizes σ - ctx.ubar) := by
      unfold z
      rw [mulVec_sub,ubar_power,smul_sub,ctx.sizes_relation hd hv σ n,
        smul_inv_smul₀ (pow_pos ctx.hβ_pos n).ne']
    have a := (hC _).trans (mul_le_mul_of_nonneg_left
      ((ctx.shrink_plane n z h).trans (mul_le_mul_of_nonneg_left
        ((hD z).trans (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
          (add_le_add_left (upper τ) _)) hd')) (pow_nonneg ctx.hnu0 _))) hc)
    rw [e,norm_smul,Real.norm_of_nonneg (pow_pos ctx.hβ_pos n).le] at a
    exact (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ ctx.hβ.le)).trans a
  have lim := ((tendsto_pow_atTop_nhds_zero_of_lt_one ctx.hnu0 ctx.hnu1).mul_const
    (D*(B+‖ctx.ubar‖))).const_mul C
  rw [zero_mul,mul_zero] at lim
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (ge_of_tendsto' lim bound) (norm_nonneg _)))

theorem subtile_volume (hd : 2 ≤ d) (hv : ctx.v = F.ell) (σ : ℕ → F.ι) (i : Fin d) :
    ctx.area (ctx.subtile σ i) = ctx.u i / (∑ j, ctx.v j * ctx.u j) := by
  simpa only [sizes,ubar,Pi.smul_apply,smul_eq_mul,psiR,div_eq_inv_mul] using
    congrFun (ctx.sizes_eq hd hv σ) i

theorem subtile_positive (hd : 2 ≤ d) (hv : ctx.v = F.ell) (σ : ℕ → F.ι) (i : Fin d) :
    0 < ctx.area (ctx.subtile σ i) := by
  rw [ctx.subtile_volume hd hv]
  exact div_pos (ctx.positive i) (Finset.sum_pos (fun j _ =>
    mul_pos (ctx.hv_pos j) (ctx.positive j)) Finset.univ_nonempty)
end
end PisotSpec.AdelicSadic.SadicGeomContext
