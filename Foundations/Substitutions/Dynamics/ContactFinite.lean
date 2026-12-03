import Foundations.Spectral.LinearDecay
import Foundations.Spectral.PerronCoordinate
import Foundations.Substitutions.Dynamics.ContactUniversal
import Foundations.Substitutions.Dynamics.ContactCharacterization

/-!
# Finite closure under stable contraction

Let `σ` have Perron data `P` (the project's constructive Perron--Frobenius).  The weight `Λ = P.omega_dual` makes the
contact theory available.  If the incidence action contracts the stable space (`Mᵏ (prs x) → 0` for every `x`, the Pisot-type
spectral condition), then the guarded lift-closure of every seed is finite.
-/

namespace Foundations.Substitutions.Dynamics.ContactFinite

open Filter Topology Foundations Foundations.WordSubstitution Foundations.Spectral
  Foundations.Substitutions.Dynamics

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- The weight of the contact theory from Perron data. -/
noncomputable def weightOfPerron {σ : Substitution A} (P : PerronData σ) :
    ContactTheory.Weight σ where
  Λ := P.omega_dual
  θ := P.lam
  pos := P.omega_dual_pos
  θ_pos := lt_trans zero_lt_one P.lam_gt_one
  hθ := by
    intro c
    rw [ContactTheory.wt_eq_sum]
    have := P.eigen_omega_dual c
    calc ∑ x, P.omega_dual x * (((σ c).count x : ℕ) : ℝ)
        = ∑ i, ((incidenceMatrix σ i c : ℕ) : ℝ) * P.omega_dual i := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          simp [incidenceMatrix_apply, mul_comm]
      _ = P.lam * P.omega_dual c := this

/-- The real incidence action as a linear map. -/
noncomputable def incLin (σ : Substitution A) : (A → ℝ) →ₗ[ℝ] (A → ℝ) :=
  Matrix.mulVecLin ((incidenceMatrix σ).map (fun n : ℕ => (n : ℝ)))

theorem incLin_apply (σ : Substitution A) (x : A → ℝ) : incLin σ x = incidenceApplyReal σ x := by
  funext i
  simp [incLin, Matrix.mulVec, dotProduct, incidenceApplyReal]

/-- The Perron coordinate functional. -/
noncomputable def phi {σ : Substitution A} (P : PerronData σ) : (A → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ a, x a * P.omega_dual a
  map_add' x y := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.mul_sum, mul_assoc]

/-- The stable projection as a linear map. -/
noncomputable def prsLin {σ : Substitution A} (P : PerronData σ) : (A → ℝ) →ₗ[ℝ] (A → ℝ) :=
  LinearMap.id - (phi P).smulRight P.omega

theorem prsLin_apply {σ : Substitution A} (P : PerronData σ) (x : A → ℝ) : prsLin P x = P.prs x := by
  funext a
  simp [prsLin, phi, PerronData.prs, PerronData.pru, LinearMap.smulRight_apply]

/-- `M` on the stable space, extended by `0` on the Perron line. -/
noncomputable def stableMap {σ : Substitution A} (P : PerronData σ) : (A → ℝ) →ₗ[ℝ] (A → ℝ) :=
  incLin σ ∘ₗ prsLin P

theorem prs_prs {σ : Substitution A} (P : PerronData σ) (x : A → ℝ) : P.prs (P.prs x) = P.prs x := by
  funext a
  have h : P.pru (P.prs x) a = 0 := by
    have := congrFun (P.pru_prs x) a
    simpa using this
  show P.prs x a - P.pru (P.prs x) a = P.prs x a
  rw [h]; ring

theorem prs_iterate {σ : Substitution A} (P : PerronData σ) (n : ℕ) (x : A → ℝ) :
    P.prs ((incidenceApplyReal σ)^[n] x) = (incidenceApplyReal σ)^[n] (P.prs x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, P.prs_incidence]

theorem stableMap_iterate {σ : Substitution A} (P : PerronData σ) (n : ℕ) (x : A → ℝ) :
    (⇑(stableMap P))^[n + 1] x = (incidenceApplyReal σ)^[n + 1] (P.prs x) := by
  induction n with
  | zero =>
    simp [stableMap, incLin_apply, prsLin_apply]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [stableMap, LinearMap.comp_apply, incLin_apply, prsLin_apply]
    rw [prs_iterate, prs_prs, Function.iterate_succ_apply' (incidenceApplyReal σ) (n + 1)]


/-! ### casting and bounds -/


theorem cast_Mv (σ : Substitution A) (E : A → ℤ) :
    latticeToReal (ContactTheory.Mv σ E) = incidenceApplyReal σ (latticeToReal E) := by
  funext i
  simp [latticeToReal, ContactTheory.Mv, incidenceApplyReal, incidenceMatrix_apply]

theorem cast_Mn (σ : Substitution A) (n : ℕ) (E : A → ℤ) :
    latticeToReal (ContactCone.Mn σ n E) = (incidenceApplyReal σ)^[n] (latticeToReal E) := by
  induction n generalizing E with
  | zero => rfl
  | succ n ih =>
    rw [ContactCone.Mn_succ, cast_Mv, ih, Function.iterate_succ_apply']

theorem cast_add (E F : A → ℤ) : latticeToReal (E + F) = latticeToReal E + latticeToReal F := by
  funext a; simp [latticeToReal]

theorem cast_sum (S : Finset ℕ) (f : ℕ → A → ℤ) :
    latticeToReal (∑ m ∈ S, f m) = ∑ m ∈ S, latticeToReal (f m) := by
  classical
  induction S using Finset.induction_on with
  | empty => funext a; simp [latticeToReal]
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, cast_add, ih]

/-- The longest image. -/
def Lmax (σ : Substitution A) : ℕ := Finset.univ.sup (fun c => (σ c).length)

theorem pv_le_length (w : List A) (x : A) : ContactTheory.pv w x ≤ (w.length : ℤ) := by
  have : w.count x ≤ w.length := List.count_le_length
  simp only [ContactTheory.pv]
  exact_mod_cast this

theorem edgeVec_abs_le (σ : Substitution A) (κ : ContactTheory.Vtx A) (s t : ℕ) (x : A) :
    |ContactUniversal.edgeVec σ κ s t x| ≤ (Lmax σ : ℤ) := by
  have h1 : ((σ κ.2.1).take s).length ≤ Lmax σ :=
    (List.length_take_le' _ _).trans (Finset.le_sup (f := fun c => (σ c).length) (Finset.mem_univ _))
  have h2 : ((σ κ.2.2).take t).length ≤ Lmax σ :=
    (List.length_take_le' _ _).trans (Finset.le_sup (f := fun c => (σ c).length) (Finset.mem_univ _))
  have a1 := pv_le_length ((σ κ.2.1).take s) x
  have a2 := pv_le_length ((σ κ.2.2).take t) x
  have n1 : 0 ≤ ContactTheory.pv ((σ κ.2.1).take s) x := by simp [ContactTheory.pv]
  have n2 : 0 ≤ ContactTheory.pv ((σ κ.2.2).take t) x := by simp [ContactTheory.pv]
  have h1' : (((σ κ.2.1).take s).length : ℤ) ≤ (Lmax σ : ℤ) := by exact_mod_cast h1
  have h2' : (((σ κ.2.2).take t).length : ℤ) ≤ (Lmax σ : ℤ) := by exact_mod_cast h2
  simp only [ContactUniversal.edgeVec, Pi.sub_apply]
  rw [abs_le]
  constructor <;> linarith

theorem stepVec_abs_le (σ : Substitution A) (κ : ContactTheory.Vtx A) (ds : List (ℕ × ℕ)) (m : ℕ) (x : A) :
    |ContactUniversal.stepVec σ κ ds m x| ≤ (Lmax σ : ℤ) := by
  unfold ContactUniversal.stepVec
  cases h : ContactUniversal.liftSeq σ κ (ds.take m) with
  | none => simp
  | some κm => simpa using edgeVec_abs_le σ κm _ _ x

/-- Norm bound on a cast integer vector from entrywise bounds. -/
theorem norm_cast_le (E : A → ℤ) (B : ℝ) (hB : 0 ≤ B) (h : ∀ x, |(E x : ℝ)| ≤ B) :
    ‖latticeToReal E‖ ≤ B := by
  refine (pi_norm_le_iff_of_nonneg hB).2 (fun x => ?_)
  simpa [latticeToReal] using h x

/-- Boundedness of the stable projection. -/
noncomputable def Kprs {σ : Substitution A} (P : PerronData σ) : ℝ :=
  1 + (∑ b, P.omega_dual b) * (∑ a, P.omega a)

theorem Kprs_nonneg {σ : Substitution A} (P : PerronData σ) : 0 ≤ Kprs P := by
  unfold Kprs
  have h1 : 0 ≤ ∑ b, P.omega_dual b := Finset.sum_nonneg (fun b _ => (P.omega_dual_pos b).le)
  have h2 : 0 ≤ ∑ a, P.omega a := Finset.sum_nonneg (fun a _ => (P.omega_pos a).le)
  positivity

theorem pru_norm_le {σ : Substitution A} (P : PerronData σ) (z : A → ℝ) :
    ‖P.pru z‖ ≤ (∑ b, P.omega_dual b) * (∑ a, P.omega a) * ‖z‖ := by
  have h1 : 0 ≤ ∑ b, P.omega_dual b := Finset.sum_nonneg (fun b _ => (P.omega_dual_pos b).le)
  have h2 : 0 ≤ ∑ a, P.omega a := Finset.sum_nonneg (fun a _ => (P.omega_pos a).le)
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 (fun a => ?_)
  rw [Real.norm_eq_abs, PerronData.pru]
  have hc : |∑ b, z b * P.omega_dual b| ≤ ‖z‖ * ∑ b, P.omega_dual b := by
    calc |∑ b, z b * P.omega_dual b| ≤ ∑ b, |z b * P.omega_dual b| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ b, ‖z‖ * P.omega_dual b := Finset.sum_le_sum (fun b _ => by
            rw [abs_mul, abs_of_pos (P.omega_dual_pos b)]
            exact mul_le_mul_of_nonneg_right (norm_le_pi_norm z b) (P.omega_dual_pos b).le)
      _ = ‖z‖ * ∑ b, P.omega_dual b := by rw [Finset.mul_sum]
  have hoa : P.omega a ≤ ∑ a, P.omega a :=
    Finset.single_le_sum (f := P.omega) (fun a _ => (P.omega_pos a).le) (Finset.mem_univ a)
  rw [abs_mul, abs_of_pos (P.omega_pos a)]
  calc |∑ b, z b * P.omega_dual b| * P.omega a ≤ (‖z‖ * ∑ b, P.omega_dual b) * ∑ a, P.omega a :=
        mul_le_mul hc hoa (P.omega_pos a).le (by positivity)
    _ = (∑ b, P.omega_dual b) * (∑ a, P.omega a) * ‖z‖ := by ring

theorem prs_norm_le {σ : Substitution A} (P : PerronData σ) (z : A → ℝ) :
    ‖P.prs z‖ ≤ Kprs P * ‖z‖ := by
  have h : P.prs z = z - P.pru z := rfl
  calc ‖P.prs z‖ = ‖z - P.pru z‖ := by rw [h]
    _ ≤ ‖z‖ + ‖P.pru z‖ := norm_sub_le _ _
    _ ≤ ‖z‖ + (∑ b, P.omega_dual b) * (∑ a, P.omega a) * ‖z‖ := by
        gcongr
        exact pru_norm_le P z
    _ = Kprs P * ‖z‖ := by unfold Kprs; ring


/-! ### the stable part of a digit path is bounded -/

section stable

variable {σ : Substitution A} (P : PerronData σ)

/-- Per-step operator bound on the stable part. -/
noncomputable def tt (j : ℕ) : ℝ :=
  (if j = 0 then Kprs P else 0) + LinearDecay.opSum (stableMap P) j

theorem term_bound (j : ℕ) (z : A → ℝ) :
    ‖(incidenceApplyReal σ)^[j] (P.prs z)‖ ≤ tt P j * ‖z‖ := by
  cases j with
  | zero =>
    simp only [tt, Function.iterate_zero, id, if_true]
    have h1 := prs_norm_le P z
    have h2 := LinearDecay.opSum_nonneg (stableMap P) 0
    nlinarith [norm_nonneg z]
  | succ n =>
    rw [← stableMap_iterate P n z]
    have := LinearDecay.norm_iterate_le (stableMap P) (n + 1) z
    simpa [tt] using this

theorem tt_sum_le (R : ℝ) (hR : ∀ N, ∑ j ∈ Finset.range N, LinearDecay.opSum (stableMap P) j ≤ R)
    (k : ℕ) : ∑ j ∈ Finset.range k, tt P j ≤ Kprs P + R := by
  unfold tt
  rw [Finset.sum_add_distrib]
  have h1 : ∑ j ∈ Finset.range k, (if j = 0 then Kprs P else 0) ≤ Kprs P := by
    rw [Finset.sum_ite_eq' (Finset.range k) 0 (fun _ => Kprs P)]
    split_ifs
    · exact le_refl _
    · exact Kprs_nonneg P
  linarith [hR k]

theorem tt_le (R : ℝ) (hR : ∀ N, ∑ j ∈ Finset.range N, LinearDecay.opSum (stableMap P) j ≤ R)
    (k : ℕ) : tt P k ≤ Kprs P + R := by
  unfold tt
  have h1 : (if k = 0 then Kprs P else 0) ≤ Kprs P := by
    split_ifs
    · exact le_refl _
    · exact Kprs_nonneg P
  have h2 : LinearDecay.opSum (stableMap P) k ≤ R := by
    have := Finset.single_le_sum (f := fun j => LinearDecay.opSum (stableMap P) j)
      (fun j _ => LinearDecay.opSum_nonneg (stableMap P) j) (Finset.mem_range.2 (Nat.lt_succ_self k))
    exact this.trans (hR (k + 1))
  linarith

/-- Abstract unrolled bound for the stable part. -/
theorem stable_unrolled_bound (R : ℝ)
    (hR : ∀ N, ∑ j ∈ Finset.range N, LinearDecay.opSum (stableMap P) j ≤ R)
    (k : ℕ) (y : A → ℝ) (c : ℕ → A → ℝ) (C : ℝ) (hC : ∀ m, ‖c m‖ ≤ C) (hC0 : 0 ≤ C) :
    ‖P.prs ((incidenceApplyReal σ)^[k] y +
        ∑ m ∈ Finset.range k, (incidenceApplyReal σ)^[k - 1 - m] (c m))‖ ≤
      (Kprs P + R) * ‖y‖ + (Kprs P + R) * C := by
  have hprs_add : ∀ a b : A → ℝ, P.prs (a + b) = P.prs a + P.prs b := fun a b => by
    simpa [prsLin_apply] using (prsLin P).map_add a b
  have hprs_sum : ∀ (S : Finset ℕ) (g : ℕ → A → ℝ), P.prs (∑ m ∈ S, g m) = ∑ m ∈ S, P.prs (g m) := by
    intro S g
    calc P.prs (∑ m ∈ S, g m) = prsLin P (∑ m ∈ S, g m) := (prsLin_apply P _).symm
      _ = ∑ m ∈ S, prsLin P (g m) := map_sum _ _ _
      _ = ∑ m ∈ S, P.prs (g m) := by simp only [prsLin_apply]
  rw [hprs_add, hprs_sum]
  simp only [prs_iterate]
  refine (norm_add_le _ _).trans ?_
  have h0 : ‖(incidenceApplyReal σ)^[k] (P.prs y)‖ ≤ (Kprs P + R) * ‖y‖ :=
    (term_bound P k y).trans (mul_le_mul_of_nonneg_right (tt_le P R hR k) (norm_nonneg _))
  have h1 : ‖∑ m ∈ Finset.range k, (incidenceApplyReal σ)^[k - 1 - m] (P.prs (c m))‖ ≤
      (Kprs P + R) * C := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ m ∈ Finset.range k, ‖(incidenceApplyReal σ)^[k - 1 - m] (P.prs (c m))‖
        ≤ ∑ m ∈ Finset.range k, tt P (k - 1 - m) * C := by
          refine Finset.sum_le_sum (fun m _ => ?_)
          exact (term_bound P _ _).trans
            (mul_le_mul_of_nonneg_left (hC m) (by
              unfold tt
              have h1 : 0 ≤ (if k - 1 - m = 0 then Kprs P else 0) := by
                split_ifs
                · exact Kprs_nonneg P
                · exact le_refl _
              linarith [LinearDecay.opSum_nonneg (stableMap P) (k - 1 - m)]))
      _ = (∑ m ∈ Finset.range k, tt P (k - 1 - m)) * C := by rw [Finset.sum_mul]
      _ = (∑ j ∈ Finset.range k, tt P j) * C := by
          rw [Finset.sum_range_reflect (fun j => tt P j) k]
      _ ≤ (Kprs P + R) * C := mul_le_mul_of_nonneg_right (tt_sum_le P R hR k) hC0
  linarith

end stable


/-! ### finiteness of the closure -/

theorem creach_to_T {σ : Substitution A} (W : ContactTheory.Weight σ) {u v : List A}
    {κ : ContactTheory.Vtx A} (h : ContactTheory.CReach W u v κ) :
    ContactUniversal.CReachT σ u v κ := by
  induction h with
  | seed hc =>
    obtain ⟨i, j, hi, hj, hκ, _⟩ := hc
    exact ContactUniversal.CReachT.seed ⟨i, j, hi, hj, hκ⟩
  | step _ s t hs ht _ ih => exact ContactUniversal.CReachT.step ih s t hs ht

theorem pru_norm_le' {σ : Substitution A} (P : PerronData σ) (z : A → ℝ) :
    ‖P.pru z‖ ≤ |P.unstableCoordinate z| * ∑ a, P.omega a := by
  refine (pi_norm_le_iff_of_nonneg (by
    have : 0 ≤ ∑ a, P.omega a := Finset.sum_nonneg (fun a _ => (P.omega_pos a).le)
    positivity)).2 (fun a => ?_)
  rw [Real.norm_eq_abs, P.pru_eq_unstableCoordinate_mul, abs_mul, abs_of_pos (P.omega_pos a)]
  have hoa : P.omega a ≤ ∑ a, P.omega a :=
    Finset.single_le_sum (f := P.omega) (fun a _ => (P.omega_pos a).le) (Finset.mem_univ a)
  exact mul_le_mul_of_nonneg_left hoa (abs_nonneg _)

theorem lamE_eq_unstable {σ : Substitution A} (P : PerronData σ) (E : A → ℤ) :
    ContactTheory.lamE (weightOfPerron P).Λ E = P.unstableCoordinate (latticeToReal E) := by
  unfold ContactTheory.lamE PerronData.unstableCoordinate latticeToReal weightOfPerron
  simp only
  exact Finset.sum_congr rfl (fun a _ => by ring)

/-- **Finite closure under stable contraction.**  If the incidence action contracts the stable space, the guarded
lift-closure of every pair of words is finite. -/
theorem closure_finite {σ : Substitution A} (P : PerronData σ)
    (hstab : ∀ x : A → ℝ, Tendsto (fun k => (incidenceApplyReal σ)^[k] (P.prs x)) atTop (𝓝 0))
    (u v : List A) :
    Set.Finite {κ : ContactTheory.Vtx A | ContactTheory.CReach (weightOfPerron P) u v κ} := by
  classical
  have hdec : ∀ x, Tendsto (fun k => (⇑(stableMap P))^[k] x) atTop (𝓝 0) := by
    intro x
    refine (tendsto_add_atTop_iff_nat 1).1 ?_
    have := (hstab x).comp (tendsto_add_atTop_nat 1)
    simpa [stableMap_iterate, Function.comp_def] using this
  obtain ⟨R, hR0, hR⟩ := LinearDecay.exists_summable_bound (stableMap P) hdec
  set Lm : ℝ := (Lmax σ : ℝ) with hLm
  set N0 : ℝ := ((max u.length v.length : ℕ) : ℝ) with hN0
  set SL : ℝ := ∑ x, P.omega_dual x with hSL
  set SO : ℝ := ∑ a, P.omega a with hSO
  have hSL0 : 0 ≤ SL := Finset.sum_nonneg (fun x _ => (P.omega_dual_pos x).le)
  have hSO0 : 0 ≤ SO := Finset.sum_nonneg (fun a _ => (P.omega_pos a).le)
  set B : ℝ := (Kprs P + R) * (N0 + Lm) + SL * SO with hB
  have hK := Kprs_nonneg P
  -- every closure element has a bounded real vector
  have hbound : ∀ κ ∈ {κ : ContactTheory.Vtx A | ContactTheory.CReach (weightOfPerron P) u v κ},
      ∀ a, |(κ.1 a : ℝ)| ≤ B := by
    intro κ hκ a
    have hκ' : ContactTheory.CReach (weightOfPerron P) u v κ := hκ
    -- Perron coordinate window
    have hov : ContactTheory.ov (weightOfPerron P).Λ κ := by
      cases hκ' with
      | seed hc => obtain ⟨_, _, _, _, _, h⟩ := hc; exact h
      | step _ s t hs ht h => exact h
    have hpru : ‖P.pru (latticeToReal κ.1)‖ ≤ SL * SO := by
      refine (pru_norm_le' P _).trans ?_
      have hw := lamE_eq_unstable P κ.1
      obtain ⟨hl, hr⟩ := hov
      rw [hw] at hl hr
      have hs1 : P.omega_dual κ.2.1 ≤ SL :=
        Finset.single_le_sum (f := P.omega_dual) (fun x _ => (P.omega_dual_pos x).le) (Finset.mem_univ _)
      have hs2 : P.omega_dual κ.2.2 ≤ SL :=
        Finset.single_le_sum (f := P.omega_dual) (fun x _ => (P.omega_dual_pos x).le) (Finset.mem_univ _)
      have hl' : -P.omega_dual κ.2.1 < P.unstableCoordinate (latticeToReal κ.1) := by
        simpa [weightOfPerron] using hl
      have hr' : P.unstableCoordinate (latticeToReal κ.1) < P.omega_dual κ.2.2 := by
        simpa [weightOfPerron] using hr
      have habs : |P.unstableCoordinate (latticeToReal κ.1)| ≤ SL := by
        rw [abs_le]
        exact ⟨(neg_le_neg hs1).trans hl'.le, hr'.le.trans hs2⟩
      exact mul_le_mul_of_nonneg_right habs hSO0
    -- stable part via the digit path
    have hT := creach_to_T (weightOfPerron P) hκ'
    obtain ⟨i, j, hi, hj, ds, hds⟩ := (ContactUniversal.closure_iff_path σ u v κ).1 hT
    have hun := ContactUniversal.liftSeq_unroll σ _ ds κ hds
    set κ0 := ContactUniversal.seedV u v i j hi hj with hκ0
    have hz : latticeToReal κ.1 = (incidenceApplyReal σ)^[ds.length] (latticeToReal κ0.1) +
        ∑ m ∈ Finset.range ds.length, (incidenceApplyReal σ)^[ds.length - 1 - m]
          (latticeToReal (ContactUniversal.stepVec σ κ0 ds m)) := by
      rw [hun, cast_add, cast_Mn, cast_sum]
      congr 1
      refine Finset.sum_congr rfl (fun m _ => ?_)
      rw [cast_Mn]
    have hE0 : ‖latticeToReal κ0.1‖ ≤ N0 := by
      refine norm_cast_le _ _ (by positivity) (fun x => ?_)
      simp only [hκ0, ContactUniversal.seedV, ContactTheory.diffE, ContactTheory.pv, Pi.sub_apply]
      have a1 : (u.take i).count x ≤ max u.length v.length :=
        (List.count_le_length).trans ((List.length_take_le' _ _).trans (le_max_left _ _))
      have a2 : (v.take j).count x ≤ max u.length v.length :=
        (List.count_le_length).trans ((List.length_take_le' _ _).trans (le_max_right _ _))
      have b1 : (((u.take i).count x : ℕ) : ℝ) ≤ N0 := by rw [hN0]; exact_mod_cast a1
      have b2 : (((v.take j).count x : ℕ) : ℝ) ≤ N0 := by rw [hN0]; exact_mod_cast a2
      have c1 : (0 : ℝ) ≤ (((u.take i).count x : ℕ) : ℝ) := by positivity
      have c2 : (0 : ℝ) ≤ (((v.take j).count x : ℕ) : ℝ) := by positivity
      simp only [Int.cast_sub, Int.cast_natCast]
      rw [abs_le]
      constructor <;> linarith
    have hc : ∀ m, ‖latticeToReal (ContactUniversal.stepVec σ κ0 ds m)‖ ≤ Lm := by
      intro m
      refine norm_cast_le _ _ (by positivity) (fun x => ?_)
      have := stepVec_abs_le σ κ0 ds m x
      have h2 : |((ContactUniversal.stepVec σ κ0 ds m x : ℤ) : ℝ)| ≤ ((Lmax σ : ℤ) : ℝ) := by
        rw [← Int.cast_abs]; exact_mod_cast this
      simpa [hLm] using h2
    have hprs := stable_unrolled_bound P R hR ds.length (latticeToReal κ0.1)
      (fun m => latticeToReal (ContactUniversal.stepVec σ κ0 ds m)) Lm hc (by positivity)
    rw [← hz] at hprs
    have hprs2 : ‖P.prs (latticeToReal κ.1)‖ ≤ (Kprs P + R) * (N0 + Lm) := by
      have : (Kprs P + R) * ‖latticeToReal κ0.1‖ ≤ (Kprs P + R) * N0 :=
        mul_le_mul_of_nonneg_left hE0 (by linarith)
      nlinarith [hprs, this]
    -- combine
    have hsplit : latticeToReal κ.1 = P.pru (latticeToReal κ.1) + P.prs (latticeToReal κ.1) := by
      funext y; simp [PerronData.prs]
    have hnorm : ‖latticeToReal κ.1‖ ≤ B := by
      calc ‖latticeToReal κ.1‖ = ‖P.pru (latticeToReal κ.1) + P.prs (latticeToReal κ.1)‖ := by
            rw [← hsplit]
        _ ≤ ‖P.pru (latticeToReal κ.1)‖ + ‖P.prs (latticeToReal κ.1)‖ := norm_add_le _ _
        _ ≤ B := by rw [hB]; linarith
    have hentry : |latticeToReal κ.1 a| ≤ ‖latticeToReal κ.1‖ := by
      have := norm_le_pi_norm (latticeToReal κ.1) a
      simpa using this
    simpa [latticeToReal] using hentry.trans hnorm
  -- integer entries in a box: finitely many
  obtain ⟨Nb, hNb⟩ : ∃ Nb : ℕ, B ≤ Nb := ⟨⌈B⌉₊, Nat.le_ceil B⟩
  have hbox : Set.Finite {E : A → ℤ | ∀ a, |E a| ≤ (Nb : ℤ)} := by
    refine (Set.finite_Icc (fun _ : A => -(Nb : ℤ)) (fun _ => (Nb : ℤ))).subset ?_
    intro E hE
    refine ⟨fun a => ?_, fun a => ?_⟩
    · exact (abs_le.1 (hE a)).1
    · exact (abs_le.1 (hE a)).2
  have hfin : Set.Finite ({E : A → ℤ | ∀ a, |E a| ≤ (Nb : ℤ)} ×ˢ (Set.univ : Set A) ×ˢ (Set.univ : Set A)) :=
    hbox.prod (Set.finite_univ.prod Set.finite_univ)
  refine hfin.subset ?_
  intro κ hκ
  refine ⟨?_, Set.mem_univ _, Set.mem_univ _⟩
  intro a
  have h := hbound κ hκ a
  have h2 : |(κ.1 a : ℝ)| ≤ (Nb : ℝ) := h.trans hNb
  have : |κ.1 a| ≤ (Nb : ℤ) := by
    have : ((|κ.1 a| : ℤ) : ℝ) ≤ ((Nb : ℤ) : ℝ) := by
      rw [Int.cast_abs]; exact_mod_cast h2
    exact_mod_cast this
  exact this


/-- **Coincidence is a finite check under stable contraction.**  For a substitution with Perron data whose stable action
contracts, the guarded lift-closure of a swap seed is a finite set `S`, and the seed reaches a coincidence iff `S` contains a
stall `(0, c, c)`. -/
theorem coincidence_finite_criterion {σ : Substitution A} (P : PerronData σ)
    (hstab : ∀ x : A → ℝ, Tendsto (fun k => (incidenceApplyReal σ)^[k] (P.prs x)) atTop (𝓝 0))
    {a b : A} (hab : a ≠ b) :
    ∃ S : Finset (ContactTheory.Vtx A),
      (∀ κ, κ ∈ S ↔ ContactTheory.CReach (weightOfPerron P) [a, b] [b, a] κ) ∧
      (BalancedEnumeration.ReachesCoincidence σ ([a, b], [b, a]) ↔ ∃ c : A, ((0 : A → ℤ), c, c) ∈ S) := by
  have hfin := closure_finite P hstab [a, b] [b, a]
  refine ⟨hfin.toFinset, fun κ => by simp, ?_⟩
  rw [ContactTheory.reaches_iff_stall (weightOfPerron P) hab]
  simp

end Foundations.Substitutions.Dynamics.ContactFinite

#print axioms Foundations.Substitutions.Dynamics.ContactFinite.coincidence_finite_criterion
