/- Ravel Project, various models
Height faces for the common-matrix extension of Dan Rust and Claude.
Use the original real covering radius after choosing the required residue. -/
import Foundations.Substitutions.AdelicSadic.SetEquation
namespace PisotSpec.AdelicSadic
open Matrix Subst
noncomputable section
/-- **Lemma `lem:density` (`sadic_common_matrix_Rust_Claude.tex`)**:
For every height `h : ℝ` and every point `z ∈ H` (`psiR v z = 0`), there is a face
`(y, i) ∈ Γ_h` whose projection `proj u v y` lies within a uniform constant `r₀` of `z`. -/
theorem gamma_covering_radius {d : ℕ} [NeZero d] (u v : Fin d → ℝ)
    (hv_pos : ∀ i : Fin d, 0 < v i)
    (huv : psiR v u ≠ 0)
    (normH : (Fin d → ℝ) → ℝ)
    (hnorm_upper : ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ x : Fin d → ℝ, normH x ≤ C₂ * ‖x‖) :
    ∃ r₀ : ℝ, 0 ≤ r₀ ∧ ∀ (h : ℝ) (z : Fin d → ℝ), psiR v z = 0 →
      ∃ (y : Fin d → ℤ) (i : Fin d), Gamma v h y i ∧
        normH (proj u v (fun k => (y k : ℝ)) - z) ≤ r₀ := by
  obtain ⟨C₂, hC₂0, hC₂⟩ := hnorm_upper
  have hproj_norm : ∀ x : Fin d → ℝ,
      ‖proj u v x‖ ≤ ‖x‖ + (|psiR v x| / |psiR v u|) * ‖u‖ := by
    intro x
    simp only [proj]
    calc ‖fun i => x i - (psiR v x / psiR v u) * u i‖
        = ‖x - (psiR v x / psiR v u) • u‖ := rfl
      _ ≤ ‖x‖ + ‖(psiR v x / psiR v u) • u‖ := norm_sub_le _ _
      _ = ‖x‖ + |psiR v x / psiR v u| * ‖u‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ = ‖x‖ + (|psiR v x| / |psiR v u|) * ‖u‖ := by rw [abs_div]
  have hproj_u : proj u v u = 0 := by
    ext k
    simp only [proj, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [div_self huv, one_mul, sub_self]
  have hproj_smul : ∀ (c : ℝ) (x : Fin d → ℝ), proj u v (c • x) = c • proj u v x := by
    intro c x
    ext k
    simp only [proj, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, psiR]
    have hsum : (∑ i : Fin d, v i * (c * x i)) = c * ∑ i : Fin d, v i * x i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsum]
    ring
  let Vsum : ℝ := ∑ k : Fin d, |v k|
  let M_bound : ℝ := (Vsum + v 0 / 2) / v 0 + 1
  let e0R : Fin d → ℝ := fun k => ((Pi.single 0 (1 : ℤ) : Fin d → ℤ) k : ℝ)
  let r₀ : ℝ := C₂ * ((1 + (Vsum / |psiR v u|) * ‖u‖) + M_bound * ‖proj u v e0R‖)
  refine ⟨r₀, ?_, ?_⟩
  · have hV : 0 ≤ Vsum := Finset.sum_nonneg fun k _ => abs_nonneg _
    have hv0 : 0 < v 0 := hv_pos 0
    have hM : 0 ≤ M_bound := by positivity
    have h1 : 0 ≤ 1 + (Vsum / |psiR v u|) * ‖u‖ := by positivity
    have h2 : 0 ≤ M_bound * ‖proj u v e0R‖ := mul_nonneg hM (norm_nonneg _)
    exact mul_nonneg hC₂0 (add_nonneg h1 h2)
  · intro h z hz
    let w : Fin d → ℝ := z + ((h + v 0 / 2) / psiR v u) • u
    let y₀ : Fin d → ℤ := fun k => ⌊w k⌋
    let m : ℤ := ⌈(h - psi v y₀) / v 0⌉
    let y : Fin d → ℤ := y₀ + m • Pi.single (0 : Fin d) 1
    refine ⟨y, 0, ?_, ?_⟩
    · have hpsi_y : psi v y = psi v y₀ + (m : ℝ) * v 0 := by
        simp only [psi, y, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul]
        simp_rw [mul_add, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_eq_single 0]
        · simp [mul_comm]
        · intro k _ hk; simp [Pi.single_eq_of_ne hk]
        · intro hk; exact absurd (Finset.mem_univ 0) hk
      have hv0 : 0 < v 0 := hv_pos 0
      have hm_lo : (h - psi v y₀) / v 0 ≤ (m : ℝ) := Int.le_ceil _
      have hm_hi : (m : ℝ) < (h - psi v y₀) / v 0 + 1 := Int.ceil_lt_add_one _
      have hm_lo' : h - psi v y₀ ≤ (m : ℝ) * v 0 := (div_le_iff₀ hv0).mp hm_lo
      have hm_hi' : (m : ℝ) * v 0 < h - psi v y₀ + v 0 := by
        have hsub : (m : ℝ) - 1 < (h - psi v y₀) / v 0 := by linarith
        have hmul := (lt_div_iff₀ hv0).mp hsub
        linarith
      exact ⟨by linarith [hpsi_y], by linarith [hpsi_y]⟩
    · have hproj_z : proj u v z = z := by
        ext k
        simp only [proj, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hz, zero_div, zero_mul, sub_zero]
      have hproj_w : proj u v w = z := by
        simp only [w]
        rw [proj_add, hproj_smul, hproj_u, smul_zero, add_zero, hproj_z]
      have hy_diff : proj u v (fun k => (y k : ℝ)) - z =
          proj u v (fun k => (y₀ k : ℝ) - w k) + (m : ℝ) • proj u v e0R := by
        have hy_fun : (fun k => (y k : ℝ)) =
            (fun k => (y₀ k : ℝ)) + (m : ℝ) • e0R := by
          ext k; simp [y, e0R, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [hy_fun, proj_add, hproj_smul, ← hproj_w]
        have hsub : proj u v (fun k => (y₀ k : ℝ)) - proj u v w =
            proj u v (fun k => (y₀ k : ℝ) - w k) := by
          ext k
          simp only [proj, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, psiR, mul_sub,
            Finset.sum_sub_distrib, sub_div]
          ring
        rw [add_sub_right_comm, hsub]
      have hdiff_coord : ∀ k : Fin d, |(y₀ k : ℝ) - w k| ≤ 1 := by
        intro k
        have h1 : (y₀ k : ℝ) ≤ w k := Int.floor_le (w k)
        have h2 : w k < (y₀ k : ℝ) + 1 := Int.lt_floor_add_one (w k)
        rw [abs_le]
        exact ⟨by linarith, by linarith⟩
      have hdiff_norm : ‖(fun k => (y₀ k : ℝ) - w k)‖ ≤ 1 := by
        rw [pi_norm_le_iff_of_nonneg zero_le_one]
        intro k
        simpa [Real.norm_eq_abs] using hdiff_coord k
      have hpsi_diff : |psiR v (fun k => (y₀ k : ℝ) - w k)| ≤ Vsum := by
        calc |∑ k : Fin d, v k * ((y₀ k : ℝ) - w k)|
            ≤ ∑ k : Fin d, |v k * ((y₀ k : ℝ) - w k)| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ k : Fin d, |v k| * |(y₀ k : ℝ) - w k| :=
              Finset.sum_congr rfl fun k _ => abs_mul _ _
          _ ≤ ∑ k : Fin d, |v k| * 1 :=
              Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hdiff_coord k) (abs_nonneg _)
          _ = Vsum := by simp [Vsum]
      have hm_abs : |(m : ℝ)| ≤ M_bound := by
        have hpsi_w : psiR v w = h + v 0 / 2 := by
          simp only [w, psiR, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have hsum_add : (∑ x : Fin d, v x * (z x + (h + v 0 / 2) / (∑ x : Fin d, v x * u x) * u x)) =
              (∑ x : Fin d, v x * z x) + ((h + v 0 / 2) / (∑ x : Fin d, v x * u x)) * ∑ x : Fin d, v x * u x := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun x _ => by ring
          rw [hsum_add]
          have hz' : ∑ x : Fin d, v x * z x = 0 := hz
          have huv' : ∑ x : Fin d, v x * u x ≠ 0 := huv
          rw [hz', zero_add, div_mul_cancel₀ _ huv']
        have hh_diff : |h - psi v y₀| ≤ Vsum + v 0 / 2 := by
          have h_eq : h - psi v y₀ = -psiR v (fun k => (y₀ k : ℝ) - w k) - v 0 / 2 := by
            simp only [psi, psiR, mul_sub, Finset.sum_sub_distrib] at *
            linarith [hpsi_w]
          rw [h_eq]
          have h0 : 0 ≤ v 0 / 2 := by linarith [hv_pos 0]
          calc |-psiR v (fun k => (y₀ k : ℝ) - w k) - v 0 / 2|
              ≤ |-psiR v (fun k => (y₀ k : ℝ) - w k)| + |v 0 / 2| := abs_sub _ _
            _ = |psiR v (fun k => (y₀ k : ℝ) - w k)| + v 0 / 2 := by
                rw [abs_neg, abs_of_nonneg h0]
            _ ≤ Vsum + v 0 / 2 := add_le_add hpsi_diff le_rfl
        have hv0 : 0 < v 0 := hv_pos 0
        have hm_lo : (h - psi v y₀) / v 0 ≤ (m : ℝ) := Int.le_ceil _
        have hm_hi : (m : ℝ) < (h - psi v y₀) / v 0 + 1 := Int.ceil_lt_add_one _
        rw [abs_le]
        have hdiv : |h - psi v y₀| / v 0 ≤ (Vsum + v 0 / 2) / v 0 :=
          div_le_div_of_nonneg_right hh_diff hv0.le
        have hneg := neg_abs_le (h - psi v y₀)
        have hpos := le_abs_self (h - psi v y₀)
        constructor
        · have : -((Vsum + v 0 / 2) / v 0) ≤ (h - psi v y₀) / v 0 := by
            rw [← neg_div]; exact div_le_div_of_nonneg_right (by linarith) hv0.le
          linarith
        · have : (h - psi v y₀) / v 0 ≤ (Vsum + v 0 / 2) / v 0 :=
            div_le_div_of_nonneg_right (by linarith) hv0.le
          linarith [show (m : ℝ) ≤ (h - psi v y₀) / v 0 + 1 from le_of_lt hm_hi]
      calc normH (proj u v (fun k => (y k : ℝ)) - z)
          ≤ C₂ * ‖proj u v (fun k => (y k : ℝ)) - z‖ := hC₂ _
        _ ≤ C₂ * (‖proj u v (fun k => (y₀ k : ℝ) - w k)‖ + ‖(m : ℝ) • proj u v e0R‖) := by
            apply mul_le_mul_of_nonneg_left _ hC₂0
            rw [hy_diff]
            exact norm_add_le _ _
        _ ≤ C₂ * ((1 + (Vsum / |psiR v u|) * ‖u‖) + M_bound * ‖proj u v e0R‖) := by
            apply mul_le_mul_of_nonneg_left _ hC₂0
            apply add_le_add
            · have hp1 := hproj_norm (fun k => (y₀ k : ℝ) - w k)
              have hdiv : |psiR v (fun k => (y₀ k : ℝ) - w k)| / |psiR v u| * ‖u‖ ≤
                  (Vsum / |psiR v u|) * ‖u‖ :=
                mul_le_mul_of_nonneg_right
                  (div_le_div_of_nonneg_right hpsi_diff (abs_nonneg _)) (norm_nonneg _)
              linarith
            · rw [norm_smul, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_right hm_abs (norm_nonneg _)

/-- Local finiteness of `Γ_h` in any `normH`-ball around `z`. -/
theorem gamma_local_finite {d : ℕ} (u v : Fin d → ℝ) (_huv : psiR v u ≠ 0)
    (normH : (Fin d → ℝ) → ℝ)
    (hnorm_coercive : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Fin d → ℝ, ‖x‖ ≤ C * normH x)
    (h : ℝ) (z : Fin d → ℝ) (R : ℝ) :
    { p : (Fin d → ℤ) × Fin d | Gamma v h p.1 p.2 ∧
      normH (proj u v (fun k => (p.1 k : ℝ)) - z) ≤ R }.Finite := by
  obtain ⟨C, hC0, hC⟩ := hnorm_coercive
  let vmax : ℝ := ∑ i : Fin d, |v i|
  let Bz : ℝ := ‖z‖ + C * max 0 R + ((|h| + vmax) / |psiR v u|) * ‖u‖
  have hsub : { p : (Fin d → ℤ) × Fin d | Gamma v h p.1 p.2 ∧
      normH (proj u v (fun k => (p.1 k : ℝ)) - z) ≤ R } ⊆
      ({ x : Fin d → ℤ | ∀ k : Fin d, |(x k : ℝ)| ≤ Bz } ×ˢ (Set.univ : Set (Fin d))) := by
    rintro ⟨x, i⟩ ⟨hgam, hnorm⟩
    refine ⟨fun k => ?_, Set.mem_univ i⟩
    have hsplit : (fun r => (x r : ℝ)) =
        (proj u v (fun r => (x r : ℝ)) - z) + z + (psi v x / psiR v u) • u := by
      ext r
      simp only [proj, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, psi, psiR]
      ring
    have hnorm_proj : ‖proj u v (fun r => (x r : ℝ)) - z‖ ≤ C * max 0 R := by
      have h1 : ‖proj u v (fun r => (x r : ℝ)) - z‖ ≤ C * normH (proj u v (fun r => (x r : ℝ)) - z) := hC _
      exact h1.trans (mul_le_mul_of_nonneg_left (hnorm.trans (le_max_right 0 R)) hC0)
    have hpsi_abs : |psi v x| ≤ |h| + vmax := by
      have hlo : h ≤ psi v x := hgam.1
      have hhi : psi v x < h + v i := hgam.2
      have hvi : |v i| ≤ vmax := Finset.single_le_sum (fun j _ => abs_nonneg (v j)) (Finset.mem_univ i)
      rw [abs_le]
      constructor
      · linarith [neg_abs_le h, le_abs_self (v i)]
      · linarith [le_abs_self h, le_abs_self (v i)]
    have hnorm_x : ‖(fun r => (x r : ℝ))‖ ≤ Bz := by
      rw [hsplit]
      calc ‖(proj u v (fun r => (x r : ℝ)) - z) + z + (psi v x / psiR v u) • u‖
          ≤ ‖(proj u v (fun r => (x r : ℝ)) - z) + z‖ + ‖(psi v x / psiR v u) • u‖ := norm_add_le _ _
        _ ≤ (‖proj u v (fun r => (x r : ℝ)) - z‖ + ‖z‖) + (|psi v x| / |psiR v u|) * ‖u‖ := by
            apply add_le_add (norm_add_le _ _)
            rw [norm_smul, Real.norm_eq_abs, abs_div]
        _ ≤ (C * max 0 R + ‖z‖) + ((|h| + vmax) / |psiR v u|) * ‖u‖ := by
            apply add_le_add (add_le_add hnorm_proj le_rfl)
            exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hpsi_abs (abs_nonneg _)) (norm_nonneg _)
        _ = Bz := by simp only [Bz]; ring
    exact (Real.norm_eq_abs _ ▸ norm_le_pi_norm (fun r => (x r : ℝ)) k).trans hnorm_x
  refine Set.Finite.subset (Set.Finite.prod ?_ Set.finite_univ) hsub
  have hfin_coord : ∀ k : Fin d, { m : ℤ | |(m : ℝ)| ≤ Bz }.Finite := by
    intro k
    refine Set.Finite.subset (Set.finite_Icc (-⌈Bz⌉) ⌈Bz⌉) fun m hm => ?_
    rw [Set.mem_Icc]
    have h1 : (m : ℝ) ≤ Bz := (abs_le.mp hm).2
    have h2 : -Bz ≤ (m : ℝ) := (abs_le.mp hm).1
    have hc : Bz ≤ (⌈Bz⌉ : ℝ) := Int.le_ceil Bz
    constructor
    · exact_mod_cast (by linarith : (-⌈Bz⌉ : ℝ) ≤ m)
    · exact_mod_cast (by linarith : (m : ℝ) ≤ ⌈Bz⌉)
  exact Set.Finite.pi' fun k => hfin_coord k
variable {d : ℕ}
lemma prefix_cover_exists (w : Fin d → ℝ) (_hw : ∀ i, 0 < w i) :
    ∀ (L : List (Fin d)) (s0 t : ℝ), s0 ≤ t → t < s0 + (L.map w).sum →
      ∃ (p : List (Fin d)) (i : Fin d), p ++ [i] <+: L ∧
        s0 + (p.map w).sum ≤ t ∧ t < s0 + (p.map w).sum + w i := by
  intro L
  induction L with
  | nil => intro s0 t h1 h2; simp at h2; linarith
  | cons a L ih =>
    intro s0 t h1 h2
    by_cases ha : t < s0 + w a
    · exact ⟨[], a, by simp, by simpa using h1, by simpa using ha⟩
    · push Not at ha
      simp only [List.map_cons, List.sum_cons] at h2
      obtain ⟨p, i, hp, hp1, hp2⟩ := ih (s0 + w a) t ha (by linarith)
      refine ⟨a :: p, i, ?_, ?_, ?_⟩
      · show a :: (p ++ [i]) <+: a :: L
        exact List.cons_prefix_cons.mpr ⟨rfl, hp⟩
      · simp only [List.map_cons, List.sum_cons]; linarith
      · simp only [List.map_cons, List.sum_cons]; linarith
namespace SadicGeomContext
variable [NeZero d] {F : Family d} (ctx : SadicGeomContext d F)

theorem height_power (n : ℕ) (v : Fin d → ℤ) :
    psi ctx.v (F.mat^n *ᵥ v) = F.beta^n * psi ctx.v v := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',← mulVec_mulVec,psi_mulVec F _ ctx.hv_left,ih,pow_succ',mul_assoc]

theorem real_height_power (n : ℕ) (v : Fin d → ℝ) :
    psiR ctx.v (realPower F.mat n *ᵥ v) = F.beta^n * psiR ctx.v v := by
  induction n generalizing v with
  | zero => simp [realPower]
  | succ n ih =>
    have h : realPower F.mat (n+1) = realPower F.mat n * realPower F.mat 1 := by
      unfold realPower; rw [pow_succ,map_mul,pow_one]
    rw [h,← mulVec_mulVec,ih,pow_succ,mul_assoc]
    congr 1
    simp only [psiR,realPower,pow_one,RingHom.mapMatrix_apply,Matrix.mulVec,dotProduct,
      Matrix.map_apply,Int.coe_castRingHom,Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_assoc,← ctx.hv_left,Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm

theorem height_word (σ : ℕ → F.ι) (n : ℕ) (i : Fin d) :
    ((segWord F σ 0 n i).map ctx.v).sum = F.beta^n * ctx.v i := by
  rw [← psi_ab_eq_sum,segWord_ab,ctx.height_power]
  simp [psi,Pi.single_apply]

theorem preimage_plane (n : ℕ) (z : Fin d → ℝ) (hz : psiR ctx.v z = 0) :
    ∃ w : Fin d → ℝ, psiR ctx.v w = 0 ∧ realPower F.mat n *ᵥ w = z := by
  have inj : Function.Injective (Matrix.toLin' (realPower F.mat n)) :=
    Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr (real_nonsingular F.mat F.nonsingular n)))
  obtain ⟨w,hw⟩ := LinearMap.surjective_of_injective inj z
  refine ⟨w,?_,hw⟩
  have e : realPower F.mat n *ᵥ w = z := hw
  have a := ctx.real_height_power n w
  rw [e,hz] at a
  exact (mul_eq_zero.mp a.symm).resolve_left (pow_pos ctx.hβ_pos _).ne'

theorem shrink_plane (n : ℕ) (z : Fin d → ℝ) (hz : psiR ctx.v z = 0) :
    ctx.normH (realPower F.mat n *ᵥ z) ≤ ctx.nu^n * ctx.normH z :=
  (contr_pow_fixed F ctx.u ctx.v ctx.normH ctx.hnu0 ctx.hcomm ctx.hcontr n z
    (by simp [proj,hz])).2

theorem approximate_cover :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (σ : ℕ → F.ι) (h : ℝ) (z : Ambient F.mat),
      psiR ctx.v z.1 = 0 → ∀ n : ℕ, ∃ (x : Fin d → ℤ) (i : Fin d) (q : Ambient F.mat),
        Gamma ctx.v h x i ∧ q ∈ ctx.finiteTile σ n i ∧
        read F.mat n (ctx.liftAddress x + q).2 = read F.mat n z.2 ∧
        ctx.normH ((ctx.liftAddress x + q).1 - z.1) ≤ ctx.nu^n * B := by
  obtain ⟨B,hB,bound⟩ := gamma_covering_radius ctx.u ctx.v ctx.hv_pos ctx.huv ctx.normH ctx.hnorm_upper
  refine ⟨B,hB,fun σ h z hz n => ?_⟩
  obtain ⟨r,hr⟩ := (level F.mat n).mkQ_surjective (read F.mat n z.2)
  have h0 (a) : psiR ctx.v (ctx.liftAddress a).1 = 0 := psiR_proj _ _ _ ctx.huv
  obtain ⟨w,hw,ew⟩ := ctx.preimage_plane n (z.1 - (ctx.liftAddress r).1)
    (by rw [psiR_sub,hz,h0,sub_self])
  obtain ⟨y,j,hy,by'⟩ := bound ((h-psi ctx.v r)/F.beta^n) w hw
  let l := r + F.mat^n *ᵥ y
  have bpos := pow_pos ctx.hβ_pos n
  have e : psi ctx.v l = psi ctx.v r + F.beta^n * psi ctx.v y := by
    unfold l; rw [psi_add,ctx.height_power]
  have lo := (div_le_iff₀ bpos).mp hy.1
  have hi := mul_lt_mul_of_pos_left hy.2 bpos
  rw [mul_add,mul_div_cancel₀ _ bpos.ne'] at hi
  obtain ⟨p,i,hp,pl,pr⟩ := prefix_cover_exists ctx.v ctx.hv_pos (segWord F σ 0 n j) h (psi ctx.v l)
    (by linarith) (by rw [ctx.height_word]; linarith)
  refine ⟨l-ab p,i,ctx.liftAddress (ab p),?_,⟨ab p,⟨j,p,hp,rfl⟩,rfl⟩,?_⟩
  · unfold Gamma
    rw [psi_sub,psi_ab_eq_sum]
    constructor <;> linarith
  rw [← ctx.lift_add,sub_add_cancel,show l = r + F.mat^n *ᵥ y from rfl,
    ctx.lift_add,ctx.lift_matrix]
  constructor
  · change read F.mat n (diagonal F.mat r + act F.mat n (diagonal F.mat y)) = _
    rw [map_add,read_diag,(act_range F.mat F.nonsingular n _).mp ⟨_,rfl⟩,add_zero]
    exact hr
  · change ctx.normH ((ctx.liftAddress r).1 + realPower F.mat n *ᵥ (ctx.liftAddress y).1 - z.1) ≤ _
    have eq : (ctx.liftAddress r).1 + realPower F.mat n *ᵥ (ctx.liftAddress y).1 - z.1 =
        realPower F.mat n *ᵥ ((ctx.liftAddress y).1 - w) := by rw [mulVec_sub,ew]; abel
    rw [eq]
    exact (ctx.shrink_plane n _ (by rw [psiR_sub,h0,hw,sub_self])).trans
      (mul_le_mul_of_nonneg_left by' (pow_nonneg ctx.hnu0 _))
end SadicGeomContext
end
end PisotSpec.AdelicSadic
