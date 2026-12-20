import Foundations.Substitutions.WilsonTick.RavelCurvatureDivergence

/-! # Exact cube closure and the nonlinear covariant curl -/
namespace Foundations.Substitutions.WilsonTick
open MeasureTheory YangMills Filter
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {g : GaugeGroup} {l : ℕ+}

def transportedFace (U : Configuration g l) (x : Site l) (a i j : Axis) :=
  U (x,a) * plaquette U (x + Pi.single a 1) i j * (U (x,a))⁻¹

/-- The two adjacent-transposition sequences from ijk to kji give equal
products of based plaquettes, with the multiplication order retained. -/
theorem cube_closure (U : Configuration g l) (x : Site l) (i j k : Axis) :
    plaquette U x i j * transportedFace U x j i k * plaquette U x j k =
      transportedFace U x i j k * plaquette U x i k * transportedFace U x k i j := by
  unfold transportedFace plaquette
  rw [add_right_comm x (Pi.single j 1) (Pi.single i 1),
    add_right_comm x (Pi.single k 1) (Pi.single j 1),
    add_right_comm x (Pi.single k 1) (Pi.single i 1)]
  group

section Group
variable (G : YM.Gauge)

theorem project_deviation (u : G.El) :
    G.projectColor (G.mat u - 1) = G.curvature u := by
  apply G.colorMat_injective
  rw [G.colorMat_project,skew_projection]

def curvatureProduct (u v : G.El) := G.projectColor ((G.mat u - 1) * (G.mat v - 1))

theorem curvature_product_exact (u v : G.El) :
    G.curvature (u*v) = G.curvature u + G.curvature v + curvatureProduct G u v := by
  rw [← project_deviation,← project_deviation,← project_deviation,curvatureProduct,G.mat_mul,
    ← map_add,← map_add]
  congr 1
  noncomm_ring

theorem curvature_product_bound (u v : G.El) :
    ‖curvatureProduct G u v‖ ≤ G.colorScale * (G.chord u * G.chord v) := by
  have hp := G.colorScale_pos
  refine (G.project_norm _).trans ?_
  apply (div_le_div_of_nonneg_right (Matrix.frobenius_norm_mul _ _) hp.le).trans_eq
  change _ = G.colorScale * (‖G.mat u-1‖ / G.colorScale * (‖G.mat v-1‖ / G.colorScale))
  field_simp

def tripleRemainder (a b c : G.El) := curvatureProduct G a b + curvatureProduct G (a*b) c

theorem curvature_triple (a b c : G.El) :
    G.curvature (a*b*c) =
      G.curvature a + G.curvature b + G.curvature c + tripleRemainder G a b c := by
  rw [curvature_product_exact,curvature_product_exact,tripleRemainder]
  abel

theorem tripleRemainder_bound (a b c : G.El) :
    ‖tripleRemainder G a b c‖ ≤
      2 * G.colorScale * (G.price a + G.price b + G.price c) := by
  have hp := G.colorScale_pos
  refine (norm_add_le _ _).trans ((add_le_add (curvature_product_bound G a b)
    (curvature_product_bound G (a*b) c)).trans ?_)
  rw [← mul_add, mul_comm 2, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hp.le
  have h := mul_le_mul_of_nonneg_right (G.chord_triangle a b) (G.chord_nonneg c)
  nlinarith [G.chord_price a,G.chord_price b,G.chord_price c,sq_nonneg (G.chord a-G.chord b),
    sq_nonneg (G.chord a-G.chord c),sq_nonneg (G.chord b-G.chord c)]

end Group

def colorStep (x : Site l) (a : Axis) (d : Directions) (U : Configuration g l) : WilsonColor g :=
  (gaugeCore g).adjoint (U (x,a)) (faceColor (x + Pi.single a 1,d) U) - faceColor (x,d) U

def cubeCurl (x : Site l) (i j k : Axis) (hij : i < j) (hjk : j < k)
    (U : Configuration g l) :=
  colorStep x i ⟨(j,k),hjk⟩ U - colorStep x j ⟨(i,k),hij.trans hjk⟩ U +
    colorStep x k ⟨(i,j),hij⟩ U

theorem cubeCurl_exact (x : Site l) (i j k : Axis) (hij : i < j) (hjk : j < k)
    (U : Configuration g l) :
    let G := gaugeCore g
    cubeCurl x i j k hij hjk U =
      tripleRemainder G (plaquette U x i j) (transportedFace U x j i k) (plaquette U x j k) -
      tripleRemainder G (transportedFace U x i j k) (plaquette U x i k) (transportedFace U x k i j) := by
  let G := gaugeCore g
  have e := congrArg G.curvature (cube_closure U x i j k)
  have h := (curvature_triple G (plaquette U x i j) (transportedFace U x j i k)
    (plaquette U x j k)).symm.trans (e.trans (curvature_triple G (transportedFace U x i j k)
      (plaquette U x i k) (transportedFace U x k i j)))
  have step (a : Axis) (d : Directions) :
      colorStep x a d U = G.curvature (transportedFace U x a d.val.1 d.val.2) -
        G.curvature (plaquette U x d.val.1 d.val.2) := by
    exact congrArg (· - G.curvature (plaquette U x d.val.1 d.val.2))
      (G.curvature_conjugate (U (x,a)) (plaquette U (x+Pi.single a 1) d.val.1 d.val.2)).symm
  simp only [cubeCurl,step]
  have key {E : Type} [AddCommGroup E] (a b c d e f r s : E)
      (hs : a+b+c+r = d+e+f+s) : d-c-(b-e)+(f-a) = r-s := by
    have hr : r = d+e+f+s - (a+b+c) := by rw [← hs]; abel
    rw [hr]; abel
  exact key _ _ _ _ _ _ _ _ h


/-- The two triples are precisely the six faces of the elementary cube. -/
def cubeFaces (x : Site l) (i j k : Axis) (hij : i < j) (hjk : j < k) :
    Fin 6 → Site l × Directions :=
  ![(x,⟨(i,j),hij⟩),(x + Pi.single j 1,⟨(i,k),hij.trans hjk⟩),(x,⟨(j,k),hjk⟩),
    (x + Pi.single i 1,⟨(j,k),hjk⟩),(x,⟨(i,k),hij.trans hjk⟩),(x + Pi.single k 1,⟨(i,j),hij⟩)]

theorem cubeCurl_bound (x : Site l) (i j k : Axis) (hij : i < j) (hjk : j < k)
    (U : Configuration g l) :
    let p := cubeFaces x i j k hij hjk
    ‖cubeCurl x i j k hij hjk U‖ ≤ 2 * (gaugeCore g).colorScale *
      ∑ a, plaqEnergy (p a).1 (p a).2 U := by
  let G := gaugeCore g
  have trans (a : Axis) (d : Directions) :
      G.price (transportedFace U x a d.val.1 d.val.2) = plaqEnergy (x + Pi.single a 1) d U :=
    G.price_conj (U (x,a)) (plaquette U (x + Pi.single a 1) d.val.1 d.val.2)
  have a := tripleRemainder_bound G (plaquette U x i j) (transportedFace U x j i k) (plaquette U x j k)
  have b := tripleRemainder_bound G (transportedFace U x i j k) (plaquette U x i k) (transportedFace U x k i j)
  have e₁ : G.price (transportedFace U x j i k) = _ := trans j ⟨(i,k),hij.trans hjk⟩
  have e₂ : G.price (transportedFace U x i j k) = _ := trans i ⟨(j,k),hjk⟩
  have e₃ : G.price (transportedFace U x k i j) = _ := trans k ⟨(i,j),hij⟩
  rw [e₁] at a
  rw [e₂,e₃] at b
  dsimp only
  rw [cubeCurl_exact]
  refine (norm_sub_le _ _).trans ((add_le_add a b).trans_eq ?_)
  rw [← mul_add]
  congr 1
  simp only [cubeFaces,Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_zero,
    Matrix.cons_val_succ,add_zero]
  change plaqEnergy x ⟨(i,j),hij⟩ U + _ + plaqEnergy x ⟨(j,k),hjk⟩ U +
    (_ + plaqEnergy x ⟨(i,k),hij.trans hjk⟩ U + _) = _
  ring

theorem cubeCurl_continuous (x : Site l) (i j k : Axis) (hij : i < j) (hjk : j < k) :
    Continuous (cubeCurl (g := g) x i j k hij hjk) := by
  have hc (a : Axis) (d : Directions) : Continuous (colorStep (g := g) x a d) := by
    have eq : colorStep (g := g) x a d = fun U =>
        (gaugeCore g).curvature (transportedFace U x a d.val.1 d.val.2) -
          (gaugeCore g).curvature (plaquette U x d.val.1 d.val.2) := by
      funext U
      exact congrArg (· - (gaugeCore g).curvature (plaquette U x d.val.1 d.val.2))
        ((gaugeCore g).curvature_conjugate (U (x,a))
          (plaquette U (x+Pi.single a 1) d.val.1 d.val.2)).symm
    rw [eq]
    have ht : Continuous (fun U : Configuration g l => transportedFace U x a d.val.1 d.val.2) :=
      ((continuous_apply (x,a)).mul (plaquette_continuous _ _ _)).mul (continuous_apply _).inv
    exact ((gaugeCore g).continuous_curvature.comp ht).sub
      ((gaugeCore g).continuous_curvature.comp (plaquette_continuous x d.val.1 d.val.2))
  exact ((hc i _).sub (hc j _)).add (hc k _)

/-- At the native curvature normalization the nonlinear curl tends to
zero in mean square uniformly, with one inverse power of coupling. -/
theorem cubeCurl_second_moment (g : GaugeGroup) (haar : Measure g.image)
    [IsProbabilityMeasure haar] [haar.IsHaarMeasure] :
    ∃ K > 0, ∀ (l : ℕ+) (h : ℕ), l.val = 2*h → 2 ≤ h →
      ∀ β : ℝ, 2 ≤ β → β ≤ (l.val : ℝ) →
      ∀ (x : Site l) (i j k : Axis) (hij : i < j) (hjk : j < k),
        β ^ 2 * (∫ U, ‖cubeCurl x i j k hij hjk U‖^2 ∂wilsonLaw g l β haar) ≤ K := by
  obtain ⟨D,_,bound⟩ := wilson_plaquette_inverse_coupling_moments g haar
  let c := (gaugeCore g).colorScale
  have hp : 0 < c := (gaugeCore g).colorScale_pos
  refine ⟨(4*c)^2 * 6 * (6*(2*Real.exp D)),by positivity,
    fun l h hl hh β hb hL x i j k hij hjk => ?_⟩
  let μ := wilsonLaw g l β haar
  let p := cubeFaces x i j k hij hjk
  let F (a : Fin 6) (U : Configuration g l) := β/2 * plaqEnergy (p a).1 (p a).2 U
  have hi (a) : Integrable (fun U => F a U ^ 2) μ :=
    (((plaqEnergy_continuous _ _).const_mul _).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hic : Integrable (fun U => β^2 * ‖cubeCurl x i j k hij hjk U‖^2) μ :=
    (((cubeCurl_continuous _ _ _ _ _ _).norm.pow 2).const_mul _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← integral_const_mul]
  calc
    _ ≤ ∫ U, (4*c)^2 * 6 * ∑ a, F a U ^ 2 ∂μ := by
      apply integral_mono hic ((integrable_finsetSum _ fun a _ => hi a).const_mul _)
      intro U
      have he : β * ‖cubeCurl x i j k hij hjk U‖ ≤ (4*c) * ∑ a, F a U := by
        apply (mul_le_mul_of_nonneg_left (cubeCurl_bound x i j k hij hjk U)
          (by linarith : 0 ≤ β)).trans_eq
        unfold F c p
        rw [← Finset.mul_sum]
        ring
      have q := pow_le_pow_left₀ (mul_nonneg (by linarith) (norm_nonneg _)) he 2
      rw [mul_pow,mul_pow] at q
      have cs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun a => F a U)
      rw [Finset.card_univ,Fintype.card_fin] at cs
      norm_num at cs
      refine q.trans ?_
      dsimp only
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left cs (sq_nonneg _)
    _ ≤ _ := by
      rw [integral_const_mul, integral_finsetSum _ fun a _ => hi a]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc
        _ ≤ ∑ _a : Fin 6, 2 * Real.exp D := by
          refine Finset.sum_le_sum fun a _ => ?_
          exact bound l h hl hh β hb hL (p a).1 (p a).2 2
        _ = _ := by simp


open scoped InnerProductSpace

/-- A component of the transported curvature has bounded action-scale
second moment, with no restriction on the length of the transport path. -/
theorem colorProbe_second_moment (g : GaugeGroup) (haar : Measure g.image)
    [IsProbabilityMeasure haar] [haar.IsHaarMeasure] :
    ∃ K > 0, ∀ (l : ℕ+) (h : ℕ), l.val = 2*h → 2 ≤ h →
      ∀ β : ℝ, 2 ≤ β → β ≤ (l.val : ℝ) →
      ∀ (x : Site l) (d : Directions) (v : WilsonColor g), ‖v‖ = 1 →
        β * (∫ U, colorProbe x d v U ^ 2 ∂wilsonLaw g l β haar) ≤ K := by
  obtain ⟨D,_,bound⟩ := wilson_plaquette_inverse_coupling_moments g haar
  refine ⟨4 * Real.exp D, by positivity, fun l h hl hh β hb hL x d v hv => ?_⟩
  let μ := wilsonLaw g l β haar
  have h₁ : Integrable (fun U => colorProbe x d v U ^ 2) μ :=
    ((colorProbe_continuous _ _ _).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h₂ : Integrable (fun U => 2 * plaqEnergy x d U) μ :=
    ((plaqEnergy_continuous _ _).const_mul _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hh₁ : (∫ U, colorProbe x d v U ^ 2 ∂μ) ≤ ∫ U, 2 * plaqEnergy x d U ∂μ := by
    apply integral_mono h₁ h₂
    intro U
    have cs := norm_inner_le_norm (𝕜 := ℝ) v (rootedColor x d U)
    rw [hv,one_mul,Real.norm_eq_abs] at cs
    have hp := pow_le_pow_left₀ (abs_nonneg _) cs 2
    rw [sq_abs] at hp
    have he := (curvature_loss (framePlaquette x d U)).1
    rw [show holonomyEnergy (framePlaquette x d U) = plaqEnergy x d U from
      plaqEnergy_gauge x d _ U] at he
    exact hp.trans (sub_nonneg.mp he)
  rw [integral_const_mul] at hh₁
  have b := bound l h hl hh β hb hL x d 1
  simp only [pow_one,Nat.factorial_one,Nat.cast_one,one_mul,integral_const_mul] at b
  apply (mul_le_mul_of_nonneg_left hh₁ (by linarith : 0 ≤ β)).trans
  unfold μ
  linarith

/-- Paired Bianchi error in the same color tensor as the axial Ward
equation. The bound is uniform in both locations and all orientations. -/
theorem cubeCurl_probe_bound (g : GaugeGroup) (haar : Measure g.image)
    [IsProbabilityMeasure haar] [haar.IsHaarMeasure] :
    ∃ K > 0, ∀ (l : ℕ+) (h : ℕ), l.val = 2*h → 2 ≤ h →
      ∀ β : ℝ, 2 ≤ β → β ≤ (l.val : ℝ) →
      ∀ (x y : Site l) (i j k : Axis) (hij : i < j) (hjk : j < k)
        (d : Directions) (v w : WilsonColor g), ‖v‖ = 1 → ‖w‖ = 1 →
        β^3 * (∫ U, inner ℝ v (cubeCurl x i j k hij hjk U) *
          colorProbe y d w U ∂wilsonLaw g l β haar)^2 ≤ K := by
  obtain ⟨A,hA,ca⟩ := cubeCurl_second_moment g haar
  obtain ⟨B,hB,cb⟩ := colorProbe_second_moment g haar
  refine ⟨A*B, mul_pos hA hB,fun l h hl hh β hb hL x y i j k hij hjk d v w hv hw => ?_⟩
  let μ := wilsonLaw g l β haar
  let F (U : Configuration g l) := inner ℝ v (cubeCurl x i j k hij hjk U)
  let P := colorProbe y d w
  have hc : Continuous (cubeCurl (g := g) x i j k hij hjk) := cubeCurl_continuous _ _ _ _ _ _
  have hf : Continuous F := continuous_const.inner hc
  have hp : Continuous P := colorProbe_continuous y d w
  have hβ : 0 ≤ β := by linarith
  have hf' : β^2 * (∫ U, F U ^ 2 ∂μ) ≤ A := by
    apply le_trans _ (ca l h hl hh β hb hL x i j k hij hjk)
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply integral_mono ((hf.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      ((hc.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    intro U
    have e := norm_inner_le_norm (𝕜 := ℝ) v (cubeCurl x i j k hij hjk U)
    rw [hv,one_mul,Real.norm_eq_abs] at e
    exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) e 2)
  have hp' : β * (∫ U, P U ^ 2 ∂μ) ≤ B := cb l h hl hh β hb hL y d w hw
  apply (mul_le_mul_of_nonneg_left (real_pair_cs μ hf hp) (pow_nonneg hβ 3)).trans
  calc
    _ = (β^2 * ∫ U, F U ^ 2 ∂μ) * (β * ∫ U, P U ^ 2 ∂μ) := by ring
    _ ≤ A*B := mul_le_mul hf' hp' (mul_nonneg hβ (integral_nonneg fun _ => sq_nonneg _)) hA.le

end
end Foundations.Substitutions.WilsonTick

#print axioms Foundations.Substitutions.WilsonTick.cube_closure
#print axioms Foundations.Substitutions.WilsonTick.cubeCurl_second_moment

#print axioms Foundations.Substitutions.WilsonTick.cubeCurl_probe_bound
