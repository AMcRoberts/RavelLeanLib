/- Ravel Project, various models
The real shear computation from the Dan Rust and Claude proof,
and its product with the compact matrix completion. -/
import Foundations.Substitutions.AdelicSadic.Covering
namespace PisotSpec.AdelicSadic.SadicGeomContext
open Matrix Subst MeasureTheory
open scoped ENNReal
noncomputable section
attribute [local instance] discrete_residue
variable {d : ℕ} [NeZero d] {F : Family d} (ctx : SadicGeomContext d F)
lemma psiR_continuous : Continuous (psiR ctx.v) := by
  unfold psiR
  exact continuous_finsetSum Finset.univ fun i _ =>
    continuous_const.mul (continuous_apply i)

lemma proj_continuous : Continuous (proj ctx.u ctx.v) := by
  unfold proj
  exact continuous_id.sub
    (((ctx.psiR_continuous).div_const (psiR ctx.v ctx.u)).smul continuous_const)

omit [NeZero d] in
private lemma det_one_add_mul (a b : Fin d → ℝ) :
    ((1 : Matrix (Fin d) (Fin d) ℝ) + Matrix.of (fun i j => a i * b j)).det =
      1 + ∑ i : Fin d, a i * b i := by
  let x : Fin d → (Fin d → ℝ) := fun i => Pi.single i 1
  let y : Fin d → (Fin d → ℝ) := fun i => a i • b
  have hmat : (1 : Matrix (Fin d) (Fin d) ℝ) + Matrix.of (fun i j => a i * b j) =
      Matrix.of (y + x) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [x, y, add_comm]
    · simp [x, y, hij, Ne.symm hij]
  rw [hmat]
  change (Matrix.detRowAlternating : AlternatingMap ℝ (Fin d → ℝ) ℝ (Fin d)).toMultilinearMap (y + x) = _
  rw [(Matrix.detRowAlternating : AlternatingMap ℝ (Fin d → ℝ) ℝ (Fin d)).toMultilinearMap.map_add_univ y x]
  have hx1 : Matrix.of x = (1 : Matrix (Fin d) (Fin d) ℝ) := by
    ext r c; simp [x, Matrix.one_apply, Pi.single_apply, eq_comm]
  have hx_det : Matrix.detRowAlternating x = 1 := by
    change (Matrix.of x).det = 1
    rw [hx1, Matrix.det_one]
  have h0 : ∀ s : Finset (Fin d), s ≠ ∅ → (∀ k : Fin d, s ≠ {k}) →
      Matrix.detRowAlternating (s.piecewise y x) = 0 := by
    intro s hs0 hs1
    have hcard : 1 < s.card := by
      have hpos : 0 < s.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs0)
      by_contra hle
      have h1 : s.card = 1 := by omega
      obtain ⟨k, hk⟩ := Finset.card_eq_one.mp h1
      exact hs1 k hk
    obtain ⟨k₁, hk₁, k₂, hk₂, hne⟩ := Finset.one_lt_card.mp hcard
    let f : Fin d → (Fin d → ℝ) := Function.update (Function.update (s.piecewise y x) k₁ b) k₂ b
    have hf : Matrix.detRowAlternating f = 0 :=
      Matrix.detRowAlternating.map_eq_zero_of_eq f (by simp [f, hne]) hne
    have hp1 : s.piecewise y x k₁ = a k₁ • b := by simp [Finset.piecewise, hk₁, y]
    have hp2 : s.piecewise y x k₂ = a k₂ • b := by simp [Finset.piecewise, hk₂, y]
    have hupd : s.piecewise y x = Function.update (Function.update f k₁ (a k₁ • b)) k₂ (a k₂ • b) := by
      ext i j
      by_cases hi2 : i = k₂
      · subst hi2; simp [hp2]
      · by_cases hi1 : i = k₁
        · subst hi1; simp [Function.update_of_ne hi2, hp1]
        · simp [f, Function.update_of_ne hi2, Function.update_of_ne hi1]
    have hf' : Function.update (Function.update f k₂ b) k₁ b = f := by
      ext i j
      by_cases hi1 : i = k₁
      · subst hi1; simp [f, hne]
      · by_cases hi2 : i = k₂
        · subst hi2; simp [f, hne.symm]
        · simp [Function.update_of_ne hi1, Function.update_of_ne hi2]
    calc Matrix.detRowAlternating (s.piecewise y x)
        = Matrix.detRowAlternating (Function.update (Function.update f k₁ (a k₁ • b)) k₂ (a k₂ • b)) := by
          rw [hupd]
      _ = a k₂ • Matrix.detRowAlternating (Function.update (Function.update f k₁ (a k₁ • b)) k₂ b) :=
          Matrix.detRowAlternating.map_update_smul _ _ _ _
      _ = a k₂ • Matrix.detRowAlternating (Function.update (Function.update f k₂ b) k₁ (a k₁ • b)) := by
          rw [Function.update_comm hne]
      _ = a k₂ • (a k₁ • Matrix.detRowAlternating (Function.update (Function.update f k₂ b) k₁ b)) := by
          rw [Matrix.detRowAlternating.map_update_smul]
      _ = 0 := by rw [hf', hf, smul_zero, smul_zero]
  have hsing : ∀ k : Fin d,
      Matrix.detRowAlternating (({k} : Finset (Fin d)).piecewise y x) = a k * b k := by
    intro k
    have hupd : ({k} : Finset (Fin d)).piecewise y x = Function.update x k (a k • b) := by
      ext i j
      by_cases hi : i = k
      · subst hi; simp [y]
      · simp [Finset.piecewise, hi]
    rw [hupd, Matrix.detRowAlternating.map_update_smul]
    have hxk : Function.update x k b =
        Function.update x k (∑ j : Fin d, b j • x j) := by
      congr 1; ext j
      simp [x, Finset.sum_apply, Pi.single_apply]
    rw [hxk, Matrix.detRowAlternating.map_update_sum]
    have hterm : ∀ j : Fin d, b j • Matrix.detRowAlternating (Function.update x k (x j)) =
        if j = k then b k else 0 := by
      intro j
      by_cases hjk : j = k
      · subst hjk
        rw [Function.update_eq_self, hx_det, smul_eq_mul, mul_one, if_pos rfl]
      · have h0' : Matrix.detRowAlternating (Function.update x k (x j)) = 0 :=
          Matrix.detRowAlternating.map_eq_zero_of_eq _
            (by rw [Function.update_self, Function.update_of_ne hjk]) (Ne.symm hjk)
        rw [h0', smul_zero, if_neg hjk]
    simp_rw [Matrix.detRowAlternating.map_update_smul]
    rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_ite_eq', if_pos (Finset.mem_univ k),
      smul_eq_mul]
  have hempty : Matrix.detRowAlternating ((∅ : Finset (Fin d)).piecewise y x) = 1 := by
    have hp : (∅ : Finset (Fin d)).piecewise y x = x := by ext i j; simp
    rw [hp, hx_det]
  let S₀ : Finset (Finset (Fin d)) := {∅} ∪ Finset.univ.image (fun k : Fin d => ({k} : Finset (Fin d)))
  rw [← Finset.sum_subset (Finset.subset_univ S₀)]
  · rw [Finset.sum_union, Finset.sum_singleton]
    · change Matrix.detRowAlternating ((∅ : Finset (Fin d)).piecewise y x) +
          ∑ s ∈ Finset.univ.image (fun k : Fin d => ({k} : Finset (Fin d))),
            Matrix.detRowAlternating (s.piecewise y x) = 1 + ∑ i : Fin d, a i * b i
      rw [hempty, Finset.sum_image]
      · simp_rw [hsing]
      · intro a _ b _ hab; exact Finset.singleton_injective hab
    · simp only [Finset.disjoint_singleton_left, Finset.mem_image, Finset.mem_univ, true_and,
        not_exists]
      intro k hk; exact Finset.singleton_ne_empty k hk
  · intro s _ hs
    apply h0 s
    · intro h; apply hs; simp [S₀, h]
    · intro k hk; apply hs; simp [S₀, hk]

/-! ### Prisms over subsets of `H` (`lem:Xi`(d)) -/

/-- `ū = u / ψ(u)`, so that `π ū = 0` and `ψ(ū) = 1`. -/
def ubar : Fin d → ℝ := (psiR ctx.v ctx.u)⁻¹ • ctx.u

omit [NeZero d] in
lemma psiR_add' (w x y : Fin d → ℝ) : psiR w (x + y) = psiR w x + psiR w y := by
  simp only [psiR, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma psiR_ubar : psiR ctx.v ctx.ubar = 1 := by
  simp only [ubar, psiR_smul]; exact inv_mul_cancel₀ ctx.huv

lemma proj_smul_ubar (t : ℝ) : proj ctx.u ctx.v (t • ctx.ubar) = 0 := by
  have hu := ctx.huv
  ext r
  simp only [proj, ubar, psiR_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  field_simp
  ring

lemma proj_add_smul_ubar (y : Fin d → ℝ) (t : ℝ) :
    proj ctx.u ctx.v (y + t • ctx.ubar) = proj ctx.u ctx.v y := by
  rw [proj_add, ctx.proj_smul_ubar, add_zero]

lemma psiR_add_smul_ubar (y : Fin d → ℝ) (t : ℝ) :
    psiR ctx.v (y + t • ctx.ubar) = psiR ctx.v y + t := by
  rw [psiR_add', psiR_smul, ctx.psiR_ubar, mul_one]

/-- The prism `{w : a ≤ ψ(w) < b, π w ∈ E}`. -/
def slab (E : Set (Fin d → ℝ)) (a b : ℝ) : Set (Fin d → ℝ) :=
  { w | a ≤ psiR ctx.v w ∧ psiR ctx.v w < b ∧ proj ctx.u ctx.v w ∈ E }

lemma slab_measurable {E : Set (Fin d → ℝ)} (hE : MeasurableSet E) (a b : ℝ) :
    MeasurableSet (ctx.slab E a b) := by
  show MeasurableSet ({w | a ≤ psiR ctx.v w} ∩ ({w | psiR ctx.v w < b} ∩ proj ctx.u ctx.v ⁻¹' E))
  exact (measurableSet_le measurable_const ctx.psiR_continuous.measurable).inter
    ((measurableSet_lt ctx.psiR_continuous.measurable measurable_const).inter
      (hE.preimage ctx.proj_continuous.measurable))

/-- Moving along `ū` shifts the position and keeps the phase. -/
lemma slab_translate (E : Set (Fin d → ℝ)) (a b t : ℝ) :
    volume (ctx.slab E (a + t) (b + t)) = volume (ctx.slab E a b) := by
  have h : ctx.slab E a b = (fun y => y + t • ctx.ubar) ⁻¹' ctx.slab E (a + t) (b + t) := by
    ext y
    simp only [slab, Set.mem_ofPred_eq, Set.mem_preimage, ctx.psiR_add_smul_ubar,
      ctx.proj_add_smul_ubar]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨by linarith, by linarith, h3⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨by linarith, by linarith, h3⟩
  rw [h, measure_preimage_add_right]

/-- The shear `y ↦ y + (c - 1) ψ(y) ū`, scaling the position by `c` and keeping the phase. -/
def scaleMat (c : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  1 + Matrix.of (fun i j => ((c - 1) * ctx.ubar i) * ctx.v j)

lemma scaleMat_det (c : ℝ) : (ctx.scaleMat c).det = c := by
  rw [scaleMat, det_one_add_mul]
  have h : ∑ i : Fin d, (c - 1) * ctx.ubar i * ctx.v i = (c - 1) * psiR ctx.v ctx.ubar := by
    simp only [psiR, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h, ctx.psiR_ubar]; ring

lemma scaleMat_mulVec (c : ℝ) (y : Fin d → ℝ) :
    ctx.scaleMat c *ᵥ y = y + ((c - 1) * psiR ctx.v y) • ctx.ubar := by
  rw [scaleMat, Matrix.add_mulVec, Matrix.one_mulVec]
  congr 1
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, psiR,
    Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma slab_scale (E : Set (Fin d → ℝ)) {c : ℝ} (hc : 0 < c) :
    volume (ctx.slab E 0 c) = ENNReal.ofReal c * volume (ctx.slab E 0 1) := by
  have himg : ctx.slab E 0 c = (Matrix.toLin' (ctx.scaleMat c)) '' ctx.slab E 0 1 := by
    ext z
    simp only [slab, Set.mem_ofPred_eq, Set.mem_image, Matrix.toLin'_apply, ctx.scaleMat_mulVec]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨z + ((1 / c - 1) * psiR ctx.v z) • ctx.ubar, ⟨?_, ?_, ?_⟩, ?_⟩
      · rw [ctx.psiR_add_smul_ubar]
        have : psiR ctx.v z + (1 / c - 1) * psiR ctx.v z = psiR ctx.v z / c := by field_simp; ring
        rw [this]; positivity
      · rw [ctx.psiR_add_smul_ubar]
        have : psiR ctx.v z + (1 / c - 1) * psiR ctx.v z = psiR ctx.v z / c := by field_simp; ring
        rw [this, div_lt_one hc]; exact h2
      · rw [ctx.proj_add_smul_ubar]; exact h3
      · rw [ctx.psiR_add_smul_ubar, add_assoc, ← add_smul]
        have : (1 / c - 1) * psiR ctx.v z +
            (c - 1) * (psiR ctx.v z + (1 / c - 1) * psiR ctx.v z) = 0 := by field_simp; ring
        rw [this, zero_smul, add_zero]
    · rintro ⟨y, ⟨h1, h2, h3⟩, rfl⟩
      rw [ctx.psiR_add_smul_ubar, ctx.proj_add_smul_ubar]
      refine ⟨by nlinarith, by nlinarith, h3⟩
  rw [himg, MeasureTheory.Measure.addHaar_image_linearMap, LinearMap.det_toLin', ctx.scaleMat_det,
    abs_of_pos hc]

/-- **Prism formula** (`eq:prism`, normalized): `vol{a ≤ ψ < b, π ∈ E} = (b - a)₊ · vol{0 ≤ ψ < 1, π ∈ E}`. -/
lemma slab_volume (E : Set (Fin d → ℝ)) (a b : ℝ) :
    volume (ctx.slab E a b) = ENNReal.ofReal (b - a) * volume (ctx.slab E 0 1) := by
  rcases lt_or_ge a b with hab | hab
  · have h := ctx.slab_translate E 0 (b - a) a
    rw [zero_add, sub_add_cancel] at h
    rw [h, ctx.slab_scale E (sub_pos.mpr hab)]
  · have hempty : ctx.slab E a b = ∅ := by
      ext w; simp only [slab, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2, _⟩; linarith
    rw [hempty, measure_empty, ENNReal.ofReal_of_nonpos (by linarith), zero_mul]
local notation "E" => Ambient F.mat
local notation "μ" => adelicVolume F.mat F.nonsingular

def phase (x : E) : E := (proj ctx.u ctx.v x.1,x.2)
def prism (s : Set (E)) (a b : ℝ) :=
  {x : E | a ≤ psiR ctx.v x.1 ∧ psiR ctx.v x.1 < b ∧ ctx.phase x ∈ s}

theorem prism_measurable {s : Set (E)} (hs : MeasurableSet s) (a b : ℝ) :
    MeasurableSet (ctx.prism s a b) := by
  have c (n) : Countable (Residue F.mat n) := by
    have : Finite (Residue F.mat n) := Nat.finite_of_card_ne_zero
      (by rw [residue_card F.mat F.nonsingular]; exact pow_ne_zero _ (Int.natAbs_ne_zero.mpr F.nonsingular))
    infer_instance
  have sc (n) : SecondCountableTopology (Residue F.mat n) := by have := c n; infer_instance
  have sc2 : SecondCountableTopology (Internal F.mat) := Topology.IsInducing.subtypeVal.secondCountableTopology
  have p : Measurable ctx.phase :=
    ((ctx.proj_continuous.measurable.comp measurable_fst).prodMk measurable_snd)
  have h : Measurable (fun x : E => psiR ctx.v x.1) := ctx.psiR_continuous.measurable.comp measurable_fst
  exact (measurableSet_le measurable_const h).inter
    ((measurableSet_lt h measurable_const).inter (hs.preimage p))

theorem prism_scale {s : Set (E)} (hs : MeasurableSet s) (a b : ℝ) :
    (μ) (ctx.prism s a b) = ENNReal.ofReal (b-a) * (μ) (ctx.prism s 0 1) := by
  unfold adelicVolume
  rw [Measure.prod_apply_symm (ctx.prism_measurable hs a b),
    Measure.prod_apply_symm (ctx.prism_measurable hs 0 1),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro t
  exact ctx.slab_volume {y | (y,t) ∈ s} a b

theorem phase_expand (n : ℕ) (x : E) :
    ctx.phase (expand F.mat n x) = expand F.mat n (ctx.phase x) := by
  refine Prod.ext ?_ rfl
  change proj ctx.u ctx.v (realPower F.mat n *ᵥ x.1) =
    realPower F.mat n *ᵥ proj ctx.u ctx.v x.1
  induction n with
  | zero => simp [realPower]
  | succ n ih =>
    have h : realPower F.mat (n+1) = realPower F.mat 1 * realPower F.mat n := by
      unfold realPower; rw [pow_succ',map_mul,pow_one]
    rw [h,← mulVec_mulVec,← mulVec_mulVec,← ih]
    unfold realPower
    rw [pow_one]
    exact ctx.proj_mulVec _

theorem prism_image (n : ℕ) (s : Set (E)) :
    ctx.prism (expand F.mat n '' s) 0 1 =
      expand F.mat n '' ctx.prism s 0 (F.beta^n)⁻¹ := by
  have hp := pow_pos ctx.hβ_pos n
  ext x
  constructor
  · rintro ⟨h₀,h₁,y,hy,ey⟩
    have inj : Function.Injective (Matrix.toLin' (realPower F.mat n)) :=
      Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr
        (isUnit_iff_ne_zero.mpr (real_nonsingular F.mat F.nonsingular n)))
    obtain ⟨w,hw⟩ := LinearMap.surjective_of_injective inj x.1
    let z : E := (w,y.2)
    have he : act F.mat n y.2 = x.2 := congrArg Prod.snd ey
    have e : expand F.mat n z = x := Prod.ext hw he
    have h : psiR ctx.v x.1 = F.beta^n * psiR ctx.v w :=
      (congrArg (psiR ctx.v) hw.symm).trans (ctx.real_height_power n w)
    rw [h] at h₀ h₁
    have t : ctx.phase z = y := (expand_embedding F.mat F.nonsingular n).injective
      (by rw [← ctx.phase_expand,e,ey])
    exact ⟨z,⟨nonneg_of_mul_nonneg_right h₀ hp,
      by rw [← one_div,lt_div_iff₀ hp,mul_comm]; exact h₁, t.symm ▸ hy⟩,e⟩
  · rintro ⟨y,⟨h₀,h₁,hy⟩,rfl⟩
    refine ⟨?_,?_,_,hy,(ctx.phase_expand n y).symm⟩
    · change 0 ≤ psiR ctx.v (realPower F.mat n *ᵥ y.1)
      rw [ctx.real_height_power]; exact mul_nonneg hp.le h₀
    · change psiR ctx.v (realPower F.mat n *ᵥ y.1) < 1
      rw [ctx.real_height_power]
      rw [← one_div,lt_div_iff₀ hp,mul_comm] at h₁
      exact h₁

theorem prism_inflation (n : ℕ) {s : Set (E)} (hs : MeasurableSet s) :
    (μ) (ctx.prism (expand F.mat n '' s) 0 1) =
      ENNReal.ofReal (F.beta^n)⁻¹ * (μ) (ctx.prism s 0 1) := by
  rw [ctx.prism_image,expand_volume,ctx.prism_scale hs,sub_zero]
end
end PisotSpec.AdelicSadic.SadicGeomContext
