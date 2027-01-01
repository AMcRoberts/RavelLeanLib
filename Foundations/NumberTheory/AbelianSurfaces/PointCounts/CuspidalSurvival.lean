import Foundations.Logic.FiniteSurvivalComplete
import Foundations.NumberTheory.AbelianSurfaces.PointCounts.HeckeCoincidence
import Foundations.NumberTheory.AbelianSurfaces.ATG.Cell
import research.ChallengeCusp
import research.SignedResponse

/-! # Finite Survival & ATG Carrier Analysis for `GL_n` Cuspidality and Satake

Applies `CompleteSurvival` (`Foundations.Logic.Survival`), `ATG`, and `HeckeCoincidence` to:
1. Exclude `UpperResponse.cell` under nontrivial Hecke steps (`CellHeckeLevel` hits
   `FirstEmpty` at depth `1` with `stableImage = ∅`), pinpointing why
   `SignedResponse.response` cancels inappropriately on every nontrivial Hecke coset.
2. Discover the dominant coweight carrier `Dom` via `CompleteSurvival` on the finite
   unipotent compatibility tower `DomSurvivalLevel` (`dom_iff_survival_thread`).
3. Exclude unbounded `LocalPolyFamily` inputs (`1 < r`) from bounded `Eigenform`
   carriers (`BoundedEigenLevel` hits `FirstEmpty`), and close `Eigenform 1 ℚ`. -/

namespace Foundations.NumberTheory.AbelianSurfaces.PointCounts.CuspidalSurvival

open Foundations.NumberTheory.AbelianSurfaces.ATG.Phase
open Foundations.Logic.Survival
open Scalar Scalar.Places Scalar.Betti Scalar.ArithmeticDiagram Scalar.Cusp ATG LocalHecke
open NumberField IsDedekindDomain Matrix RamanujanBound.Statement
open PointCounts.GlobalGLn PointCounts.GlobalGLn.Challenge
open scoped Classical NumberField.AdeleRing

noncomputable section
set_option autoImplicit false

section CarrierExclusion

variable {n : ℕ}

private lemma det_upper_eq_one {R : Type*} [CommRing R] {M : Matrix (Fin n) (Fin n) R}
    (hlow : ∀ i j : Fin n, j < i → M i j = 0) (hdiag : ∀ i : Fin n, M i i = 1) :
    M.det = 1 := by
  have hup : M.IsUpperTriangular := fun i j hij => hlow i j hij
  rw [Matrix.det_of_isUpperTriangular hup]
  exact Finset.prod_eq_one fun i _ => hdiag i

private lemma det_mem_localInt {w : LocalHecke.Prime} {M : Matrix (Fin n) (Fin n) (LocalField w)}
    (hM : ∀ i j, M i j ∈ LocalInt w) : M.det ∈ LocalInt w := by
  rw [Matrix.det_apply]
  refine sum_mem fun σ _ => ?_
  rw [Units.smul_def]
  exact zsmul_mem (prod_mem fun i _ => hM (σ i) i) _

private lemma val_det_glK {w : LocalHecke.Prime} (k : glK w n) :
    Valued.v k.val.val.det = 1 := by
  have h1 : k.val.val.det ∈ LocalInt w := det_mem_localInt k.property.1
  have h2 : k.val.inv.det ∈ LocalInt w := det_mem_localInt k.property.2
  have hmul : k.val.val.det * k.val.inv.det = 1 := by
    rw [← Matrix.det_mul, k.val.val_inv, Matrix.det_one]
  have hne : k.val.val.det ≠ 0 := left_ne_zero_of_mul (hmul.trans_ne one_ne_zero)
  have hinv_eq : k.val.inv.det = (k.val.val.det)⁻¹ := eq_inv_of_mul_eq_one_right hmul
  rw [hinv_eq] at h2
  have ho1 : 0 ≤ ord w k.val.val.det := (mem_int_iff_ord_nonneg w hne).mp h1
  have ho2 : 0 ≤ ord w (k.val.val.det)⁻¹ :=
    (mem_int_iff_ord_nonneg w (inv_ne_zero hne)).mp h2
  rw [ord_inv w hne] at ho2
  exact (val_eq_one_iff_ord_zero w hne).mpr (by omega)

private lemma filter_lt_card (n j : ℕ) (hjn : j ≤ n) :
    (Finset.univ.filter (fun i : Fin n => i.val < j)).card = j := by
  have hbij : Finset.univ.filter (fun i : Fin n => i.val < j) =
      Finset.image (fun t : Fin j => ⟨t.val, lt_of_lt_of_le t.isLt hjn⟩) Finset.univ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun hi => ⟨⟨i.val, hi⟩, Fin.ext rfl⟩, fun ⟨t, ht⟩ => by subst ht; exact t.isLt⟩
  rw [hbij, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by
    simpa using congrArg Fin.val h)), Finset.card_univ, Fintype.card_fin]

private lemma val_det_glHecke {w : LocalHecke.Prime} (j : ℕ) (hjn : j ≤ n) :
    Valued.v (glHecke w n j).val.det = WithZero.exp (-(j : ℤ)) := by
  have hdiag : (glHecke w n j).val =
      Matrix.diagonal (fun i : Fin n => if i.val < j then (localPi w).val else 1) := by
    ext a b
    simp [glHecke, glDiag, Matrix.diagonal]
    split_ifs <;> rfl
  rw [hdiag, Matrix.det_diagonal]
  have hprod : (∏ i : Fin n, if i.val < j then (localPi w).val else 1) = (localPi w).val ^ j := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n => i.val < j)]
    have hcard := filter_lt_card n j hjn
    have h1 : (∏ i ∈ Finset.univ.filter (fun i : Fin n => i.val < j),
        if i.val < j then (localPi w).val else 1) = (localPi w).val ^ j := by
      have hs := Finset.prod_congr (s₁ := Finset.univ.filter (fun i : Fin n => i.val < j)) rfl
        (fun i hi => if_pos (Finset.mem_filter.mp hi).2 :
          ∀ i ∈ Finset.univ.filter (fun i : Fin n => i.val < j),
            (if i.val < j then (localPi w).val else 1) = (localPi w).val)
      rw [hs, Finset.prod_const, hcard]
    have h2 : (∏ i ∈ Finset.univ.filter (fun i : Fin n => ¬ i.val < j),
        if i.val < j then (localPi w).val else 1) = 1 :=
      Finset.prod_eq_one fun i hi => if_neg (Finset.mem_filter.mp hi).2
    rw [h1, h2, mul_one]
  rw [hprod, map_pow, val_localPi, ← WithZero.exp_nsmul]
  congr 1
  simp

private lemma not_cell_hecke_sheet (w : LocalHecke.Prime) (j : ℕ) (hj1 : 1 ≤ j) (hjn : j ≤ n)
    (s : Sheets (glK w n) (glHecke w n j)) :
    ¬ cell (finite n (1 * matrixAt w (s.out.val * glHecke w n j))) := by
  rw [one_mul, matrix_at]
  rintro ⟨u, hu⟩
  have hk_mem : (projGLAt n w u.val)⁻¹ * (s.out.val * glHecke w n j) ∈ glK w n := by
    have hm := (mem_integralLevelGL_iff _).mp hu w
    rwa [map_mul, map_inv, projGLAt_embedGLAt_same] at hm
  have hdet_u : (projGLAt n w u.val).val.det = 1 :=
    det_upper_eq_one
      (fun a b h => by
        have hu0 : u.val.val a b = 0 := u.property.1.1 a b h
        change (u.val.val a b) w = 0
        rw [hu0]
        rfl)
      (fun a => by
        have hu1 : u.val.val a a = 1 := u.property.1.2 a
        change (u.val.val a a) w = 1
        rw [hu1]
        rfl)
  have hdet_inv : ((projGLAt n w u.val)⁻¹).val.det = 1 := by
    have hm : (((projGLAt n w u.val)⁻¹ * projGLAt n w u.val).val).det = 1 := by simp
    rw [Units.val_mul, Matrix.det_mul, hdet_u, mul_one] at hm
    exact hm
  have hval_k : Valued.v (((projGLAt n w u.val)⁻¹ * (s.out.val * glHecke w n j)).val.det) = 1 :=
    val_det_glK ⟨_, hk_mem⟩
  have hval_sg : Valued.v (s.out.val * glHecke w n j).val.det = 1 := by
    rw [Units.val_mul, Matrix.det_mul, map_mul,
      show Valued.v ((projGLAt n w u.val)⁻¹).val.det = 1 from by rw [hdet_inv, map_one],
      one_mul] at hval_k
    exact hval_k
  have hval_hecke : Valued.v (s.out.val * glHecke w n j).val.det = WithZero.exp (-(j : ℤ)) := by
    rw [Units.val_mul, Matrix.det_mul, map_mul, val_det_glK s.out, one_mul, val_det_glHecke j hjn]
  rw [hval_hecke, ← WithZero.exp_zero, WithZero.exp_inj] at hval_sg
  omega

/-- Finite-survival inverse system of `k`-step Hecke cosets whose entries remain inside
`UpperResponse.cell`. Every nontrivial Hecke operator (`1 ≤ j ≤ n`) fails at depth `1`. -/
def CellHeckeLevel (n : ℕ) (w : LocalHecke.Prime) (j : ℕ) (k : ℕ) : Type :=
  Fin k → { s : Sheets (glK w n) (glHecke w n j) //
    cell (finite n (1 * matrixAt w (s.out.val * glHecke w n j))) }

def cellHeckeDown (n : ℕ) (w : LocalHecke.Prime) (j : ℕ) (k : ℕ) :
    CellHeckeLevel n w j (k + 1) → CellHeckeLevel n w j k :=
  fun f i => f i.castSucc

theorem cellHecke_survival (w : LocalHecke.Prime) (j : ℕ) (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    CompleteSurvival.{0, 0} (cellHeckeDown n w j) ∧
      FirstEmpty (CellHeckeLevel n w j) 1 ∧
      ∀ k, stableImage (cellHeckeDown n w j) k = ∅ := by
  let _ : Fintype (Sheets (glK w n) (glHecke w n j)) := localSheetsGLFintype w n j hjn
  have _ : ∀ k, Finite (CellHeckeLevel n w j k) := fun k => by
    unfold CellHeckeLevel
    infer_instance
  obtain ⟨hsurv, hor⟩ := complete_survival.{0, 0} (cellHeckeDown n w j)
  have hempty1 : IsEmpty (CellHeckeLevel n w j 1) :=
    ⟨fun f => not_cell_hecke_sheet w j hj1 hjn (f 0).1 (f 0).2⟩
  rcases hor with ⟨⟨t⟩⟩ | ⟨⟨m, hm, huniq⟩, hst⟩
  · exact (hempty1.false (t.val 1)).elim
  · have hm_eq : 1 = m := by
      refine huniq 1 ⟨fun k hk => ?_, fun k hk => ?_⟩
      · have hk0 : k = 0 := by omega
        subst hk0
        exact ⟨Fin.elim0⟩
      · exact ⟨fun f => hempty1.false (project (cellHeckeDown n w j) hk f)⟩
    exact ⟨hsurv, hm_eq ▸ hm, hst⟩

/-- Noncoincidence-filtered reduction of the `GL_n` local Hecke orbit sum onto the diagonal
exit carrier `HeckeCoincidence.exits` for any root pair `r : Fin d × Fin d`: all noncoincident
pairs `p : NC` are excluded from `exits hd r`, while every `p : NC` lies in
`(packet d hd).coincidenceSupport 1`. -/
theorem hecke_orbit_eq_exits_at (w : LocalHecke.Prime) (j : ℕ) (hjn : j ≤ n)
    (ϖ : (LocalField w)ˣ) (hϖ : Valued.v ϖ.1 = WithZero.exp (-1 : ℤ))
    (f : LocalGL w n → ℂ) (hright : ∀ x k : LocalGL w n, k ∈ glK w n → f (x * k) = f x)
    (r : Fin (let _ : Fintype (Sheets (glK w n) (glHecke w n j)) := localSheetsGLFintype w n j hjn;
      Fintype.card (Sheets (glK w n) (glHecke w n j))) ×
      Fin (let _ : Fintype (Sheets (glK w n) (glHecke w n j)) := localSheetsGLFintype w n j hjn;
      Fintype.card (Sheets (glK w n) (glHecke w n j)))) :
    let _ : Fintype (Sheets (glK w n) (glHecke w n j)) := localSheetsGLFintype w n j hjn
    let d := Fintype.card (Sheets (glK w n) (glHecke w n j))
    let hd : 0 < d := Fintype.card_pos
    let idx := Fintype.equivFin (Sheets (glK w n) (glHecke w n j))
    (∑ᶠ x ∈ MulAction.orbit (maximalCompact n w)
        (QuotientGroup.mk (heckeMatrix (n := n) ϖ j) : LocalGL w n ⧸ maximalCompact n w),
      f x.out) =
      ∑ e ∈ HeckeCoincidence.exits hd r, f ((idx.symm e.1).out.val * glHecke w n j) ∧
    (∀ p : (HeckeCoincidence.packet d hd).NC, p.val ∉ HeckeCoincidence.exits hd r) ∧
    (∀ p : (HeckeCoincidence.packet d hd).NC,
      p ∈ (HeckeCoincidence.packet d hd).coincidenceSupport 1) := by
  let _ : Fintype (Sheets (glK w n) (glHecke w n j)) := localSheetsGLFintype w n j hjn
  let d := Fintype.card (Sheets (glK w n) (glHecke w n j))
  have hd : 0 < d := Fintype.card_pos
  let idx := Fintype.equivFin (Sheets (glK w n) (glHecke w n j))
  have horb := orbit_sum (glK w n) (glHecke w n j) f hright
  have hstrict := HeckeCoincidence.strict_sum hd r
    (fun e => f ((idx.symm e.1).out.val * glHecke w n j))
  have hreindex :
      (∑ s : Sheets (glK w n) (glHecke w n j), f (s.out.val * glHecke w n j)) =
      ∑ a : Fin d, f ((idx.symm a).out.val * glHecke w n j) :=
    (Equiv.sum_comp idx.symm (fun s => f (s.out.val * glHecke w n j))).symm
  refine ⟨?_, ?_, ?_⟩
  · rw [compact_eq, uniformizer_eq w n ϖ hϖ j, horb, hreindex, ← hstrict]
  · intro p hp
    exact HeckeCoincidence.no_nc hd p ((Finset.mem_filter.mp hp).1)
  · intro p
    rw [HeckeCoincidence.support hd 0]
    exact Finset.mem_univ p

/-- Noncoincidence-filtered reduction of the `GL_n` local Hecke orbit sum onto the diagonal
exit carrier `HeckeCoincidence.exits`: all noncoincident pairs `p : NC` are excluded from
`exits hd r`, while every `p : NC` lies in `(packet d hd).coincidenceSupport 1`. -/
theorem hecke_orbit_eq_exits (w : LocalHecke.Prime) (j : ℕ) (hjn : j ≤ n)
    (ϖ : (LocalField w)ˣ) (hϖ : Valued.v ϖ.1 = WithZero.exp (-1 : ℤ))
    (f : LocalGL w n → ℂ) (hright : ∀ x k : LocalGL w n, k ∈ glK w n → f (x * k) = f x) :
    let _ : Fintype (Sheets (glK w n) (glHecke w n j)) := localSheetsGLFintype w n j hjn
    let d := Fintype.card (Sheets (glK w n) (glHecke w n j))
    let hd : 0 < d := Fintype.card_pos
    let idx := Fintype.equivFin (Sheets (glK w n) (glHecke w n j))
    let r : Fin d × Fin d := (⟨0, hd⟩, ⟨0, hd⟩)
    (∑ᶠ x ∈ MulAction.orbit (maximalCompact n w)
        (QuotientGroup.mk (heckeMatrix (n := n) ϖ j) : LocalGL w n ⧸ maximalCompact n w),
      f x.out) =
      ∑ e ∈ HeckeCoincidence.exits hd r, f ((idx.symm e.1).out.val * glHecke w n j) ∧
    (∀ p : (HeckeCoincidence.packet d hd).NC, p.val ∉ HeckeCoincidence.exits hd r) ∧
    (∀ p : (HeckeCoincidence.packet d hd).NC,
      p ∈ (HeckeCoincidence.packet d hd).coincidenceSupport 1) := by
  let _ : Fintype (Sheets (glK w n) (glHecke w n j)) := localSheetsGLFintype w n j hjn
  let d := Fintype.card (Sheets (glK w n) (glHecke w n j))
  have hd : 0 < d := Fintype.card_pos
  exact hecke_orbit_eq_exits_at w j hjn ϖ hϖ f hright (⟨0, hd⟩, ⟨0, hd⟩)

theorem response_hecke_sum_zero (w : LocalHecke.Prime) (j : ℕ) (hj1 : 1 ≤ j) (hjn : j ≤ n)
    (ϖ : (LocalField w)ˣ) (hϖ : Valued.v ϖ.1 = WithZero.exp (-1 : ℤ)) :
    ∑ᶠ x ∈ MulAction.orbit (maximalCompact n w)
        (QuotientGroup.mk (heckeMatrix (n := n) ϖ j) : LocalGL w n ⧸ maximalCompact n w),
      response (1 * matrixAt w x.out) = 0 := by
  let _ : Fintype (Sheets (glK w n) (glHecke w n j)) := localSheetsGLFintype w n j hjn
  let f : LocalGL w n → ℂ := fun x => response (1 * matrixAt w x)
  have hright : ∀ x k : LocalGL w n, k ∈ glK w n → f (x * k) = f x := by
    intro x k hk
    dsimp [f]
    rw [map_mul, ← mul_assoc]
    exact unramified w k (by rw [compact_eq w n]; exact hk) (1 * matrixAt w x)
  obtain ⟨hfilt, _, _⟩ := hecke_orbit_eq_exits w j hjn ϖ hϖ f hright
  refine hfilt.trans (Finset.sum_eq_zero fun e _ => ?_)
  let s := (Fintype.equivFin (Sheets (glK w n) (glHecke w n j))).symm e.1
  have hnot := (cellHecke_survival w j hj1 hjn).2.1.2 1 le_rfl
  have hzero : finiteWave (finite n (1 * matrixAt w (s.out.val * glHecke w n j))) = 0 := by
    rw [finiteWave, dif_neg]
    intro hc
    exact hnot.false (fun _ => ⟨s, hc⟩)
  change realWave (arch n (1 * matrixAt w (s.out.val * glHecke w n j))).val *
      finiteWave (finite n (1 * matrixAt w (s.out.val * glHecke w n j))) = 0
  rw [hzero, mul_zero]

theorem full_hecke_eq_exits {bad : Finset Place} (P : LocalPolyFamily n bad)
    (v : Site bad) (j : ℕ) (hj1 : 1 ≤ j) (hjn : j ≤ n)
    (ϖ : (LocalField (placeSpectrum ℚ v.val))ˣ)
    (hϖ : Valued.v ϖ.1 = WithZero.exp (-1 : ℤ)) (g : GL (Fin n) 𝔸[ℚ]) :
    let w := placeSpectrum ℚ v.val
    let _ : Fintype (Sheets (glK w n) (glHecke w n j)) := localSheetsGLFintype w n j hjn
    let d := Fintype.card (Sheets (glK w n) (glHecke w n j))
    let hd : 0 < d := Fintype.card_pos
    let idx := Fintype.equivFin (Sheets (glK w n) (glHecke w n j))
    let r : Fin d × Fin d := (⟨0, hd⟩, ⟨0, hd⟩)
    ∑ e ∈ HeckeCoincidence.exits hd r,
      full P (g * matrixAt w ((idx.symm e.1).out.val * glHecke w n j)) =
      (√(w.asIdeal.absNorm : ℝ) : ℝ) ^ (j * (n - j)) *
        (∑ s ∈ Finset.univ.powersetCard j, ∏ i ∈ s, param P w i) * full P g := by
  let w := placeSpectrum ℚ v.val
  let _ : Fintype (Sheets (glK w n) (glHecke w n j)) := localSheetsGLFintype w n j hjn
  let f : LocalGL w n → ℂ := fun x => full P (g * matrixAt w x)
  have hright : ∀ x k : LocalGL w n, k ∈ glK w n → f (x * k) = f x := by
    intro x k hk
    dsimp [f]
    rw [map_mul, ← mul_assoc]
    exact (hasSatake P v).unramified k (by rw [compact_eq w n]; exact hk) (g * matrixAt w x)
  obtain ⟨hfilt, _, _⟩ := hecke_orbit_eq_exits w j hjn ϖ hϖ f hright
  exact hfilt.symm.trans ((hasSatake P v).hecke ϖ hϖ j hj1 hjn g)

theorem response_not_hasSatake {bad : Finset Place} (P : LocalPolyFamily n bad)
    (hn : 0 < n) (v : Site bad) :
    ¬ HasSatake (placeSpectrum ℚ v.val) (response (n := n))
      (param P (placeSpectrum ℚ v.val)) := by
  intro hs
  let w := placeSpectrum ℚ v.val
  have heq := hs.hecke (localPi w) (val_localPi w) n hn le_rfl 1
  rw [response_hecke_sum_zero w n hn le_rfl (localPi w) (val_localPi w), response_one, mul_one] at heq
  have hnorm : (√(w.asIdeal.absNorm : ℝ) : ℂ) ^ (n * (n - n)) = 1 := by simp
  rw [hnorm, one_mul] at heq
  have hcard : (Finset.univ : Finset (Fin n)).powersetCard n = {Finset.univ} := by
    ext I
    rw [Finset.mem_powersetCard, Finset.mem_singleton]
    constructor
    · intro ⟨_, hc⟩; exact Finset.eq_univ_of_card I (by simpa using hc)
    · rintro rfl; exact ⟨Finset.Subset.rfl, by simp⟩
  rw [hcard, Finset.sum_singleton] at heq
  have hnz : ∀ i : Fin n, param P w i ≠ 0 := by
    intro i
    have hq : (qNorm w : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (qNorm_pos w).ne'
    have hr : (Real.sqrt (qNorm w : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (qNorm_pos w))).ne'
    have hroot : root P w i ≠ 0 := mul_ne_zero (pow_ne_zero _ hq) (glPlaceParams P w i).ne_zero
    exact div_ne_zero hroot (pow_ne_zero _ hr)
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => hnz i) heq.symm

end CarrierExclusion

section DominantCarrierDiscovery

variable {n : ℕ}

def Dom (m : Fin n → ℤ) : Prop := ∀ i j : Fin n, i ≤ j → m j ≤ m i

lemma dom_iff_edges (m : Fin n → ℤ) :
    Dom m ↔ ∀ ed : Edge n, m ed.val ≤ m (prev ed) := by
  constructor
  · intro h ed
    exact h (prev ed) ed.val (lt_edge ed).le
  · intro h a b hab
    have hlen : ∀ d : ℕ, ∀ x y : Fin n, x.val + d = y.val → m y ≤ m x := by
      intro d
      induction d with
      | zero =>
        intro x y hxy
        have : x = y := Fin.ext (by omega)
        subst this
        exact le_rfl
      | succ d ih =>
        intro x y hxy
        have hx1 : x.val + 1 < n := by omega
        let ed : Edge n := ⟨⟨x.val + 1, hx1⟩, by simp⟩
        have hprev : prev ed = x := Fin.ext (by simp [prev, ed])
        exact (ih ed.val y (by simp [ed]; omega)).trans (hprev ▸ h ed)
    exact hlen (b.val - a.val) a b (by omega)

def localPhase (w : LocalHecke.Prime) (z : LocalField w) : ℂ :=
  phase (adeleAt w z)

private lemma localPhase_int (w : LocalHecke.Prime) {z : LocalField w} (hz : z ∈ LocalInt w) :
    localPhase w z = 1 := by
  unfold localPhase
  apply integral_phase
  intro u
  by_cases hu : u = w
  · subst u
    change (RestrictedProduct.single (fun v : HeightOneSpectrum (𝓞 ℚ) => v.adicCompletionIntegers ℚ) w z) w ∈ LocalInt w
    rw [RestrictedProduct.single_eq_same]
    exact hz
  · change (RestrictedProduct.single (fun v : HeightOneSpectrum (𝓞 ℚ) => v.adicCompletionIntegers ℚ) w z) u ∈ LocalInt u
    rw [RestrictedProduct.single_eq_of_ne _ _ hu]
    exact (LocalInt u).zero_mem

private lemma localPhase_piInv_ne_one (w : LocalHecke.Prime) :
    localPhase w (localPi w).inv ≠ 1 := by
  intro heq
  let y : 𝔸ᶠ[ℚ] := (adeleAt w (localPi w).inv).2
  have h0 : (adeleAt w (localPi w).inv).1 = 0 := rfl
  have h1 : wave (-(frac y : ℝ)) = 1 := by
    change phase (adeleAt w (localPi w).inv) = 1 at heq
    rw [phase, h0, Cusp.ratInfRingEquiv.map_zero, zero_sub] at heq
    exact heq
  have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h1
  have hk_real : ((-(frac y : ℝ) : ℝ) : ℂ) = (k : ℂ) :=
    mul_right_cancel₀ h2pi hk
  have hk_rat : frac y = (-k : ℤ) := by
    have hr : -(frac y : ℝ) = (k : ℝ) := Complex.ofReal_injective (by simpa using hk_real)
    have hr' : (frac y : ℝ) = ((-k : ℤ) : ℝ) := by
      rw [Int.cast_neg]
      exact neg_eq_iff_eq_neg.mp hr
    exact_mod_cast hr'
  have hspec := (exists_rat_sub_mem_intSubring y).choose_spec
  change y - algebraMap ℚ 𝔸ᶠ[ℚ] (frac y) ∈ intSubring ℚ at hspec
  rw [hk_rat] at hspec
  have hint_alg : algebraMap ℚ 𝔸ᶠ[ℚ] ((-k : ℤ) : ℚ) ∈ intSubring ℚ := by
    rw [map_intCast, ← zsmul_one]
    exact zsmul_mem (one_mem _) (-k)
  have hmem : y ∈ intSubring ℚ := by
    have hadd := (intSubring ℚ).add_mem hspec hint_alg
    rw [sub_add_cancel] at hadd
    exact hadd
  have hself : y w = (localPi w).inv := by
    change (RestrictedProduct.single (fun v : HeightOneSpectrum (𝓞 ℚ) => v.adicCompletionIntegers ℚ)
      w (localPi w).inv) w = (localPi w).inv
    rw [RestrictedProduct.single_eq_same]
  have hw : (localPi w).inv ∈ LocalInt w := hself ▸ hmem w
  have hpi_inv : (localPi w).inv = (localPi w).val⁻¹ := Units.val_inv_eq_inv_val (localPi w)
  have hne : (localPi w).inv ≠ 0 := hpi_inv ▸ inv_ne_zero (localPi w).ne_zero
  have ho : 0 ≤ ord w (localPi w).inv := (mem_int_iff_ord_nonneg w hne).mp hw
  have ho_neg : ord w (localPi w).inv = -1 := by
    rw [hpi_inv, ord_inv w (localPi w).ne_zero, ord_localPi]
  omega

/-- Finite-survival unipotent compatibility system at place `w` for coweight `m : Fin n → ℤ`. -/
def DomSurvivalLevel (n : ℕ) (w : LocalHecke.Prime) (m : Fin n → ℤ) (k : ℕ) : Type :=
  { _u : Unit // ∀ (ed : Edge n) (t : Fin (k + 1)),
    localPhase w ((localPi w).val ^ (m (prev ed) - m ed.val + (t.val : ℤ))) = 1 }

def domSurvivalDown (n : ℕ) (w : LocalHecke.Prime) (m : Fin n → ℤ) (k : ℕ) :
    DomSurvivalLevel n w m (k + 1) → DomSurvivalLevel n w m k :=
  fun x => ⟨(), fun ed t => x.property ed t.castSucc⟩

/-- Finite Survival discovers the dominant cone `Dom m` as the exact carrier surviving
integral unipotent character compatibility at every depth `k`. -/
theorem dom_iff_survival_thread (w : LocalHecke.Prime) (m : Fin n → ℤ) :
    CompleteSurvival.{0, 0} (domSurvivalDown n w m) ∧
      (Dom m ↔ Nonempty (Thread (domSurvivalDown n w m))) ∧
      (¬ Dom m → (∃! d, FirstEmpty (DomSurvivalLevel n w m) d) ∧
        ∀ k, stableImage (domSurvivalDown n w m) k = ∅) := by
  have _ : ∀ k, Finite (DomSurvivalLevel n w m k) := fun k => by
    unfold DomSurvivalLevel
    infer_instance
  obtain ⟨hsurv, hor⟩ := complete_survival.{0, 0} (domSurvivalDown n w m)
  have hiff : Dom m ↔ Nonempty (Thread (domSurvivalDown n w m)) := by
    constructor
    · intro hdom
      rw [hsurv.existence]
      intro k
      refine ⟨⟨(), fun ed t => localPhase_int w ?_⟩⟩
      have hne : (localPi w).val ^ (m (prev ed) - m ed.val + (t.val : ℤ)) ≠ 0 :=
        zpow_ne_zero _ (localPi w).ne_zero
      rw [mem_int_iff_ord_nonneg w hne, ord_zpow]
      have hed := hdom (prev ed) ed.val (lt_edge ed).le
      omega
    · rintro ⟨⟨th, _⟩⟩
      rw [dom_iff_edges]
      intro ed
      by_contra hlt
      have hgt : m (prev ed) < m ed.val := lt_of_not_ge hlt
      let d : ℕ := (m ed.val - m (prev ed)).toNat - 1
      let t : Fin (d + 1) := ⟨d, Nat.lt_succ_self d⟩
      have hexp : m (prev ed) - m ed.val + (t.val : ℤ) = -1 := by
        dsimp [t, d]; omega
      have h1 := (th d).property ed t
      rw [hexp, _root_.zpow_neg_one, ← Units.val_inv_eq_inv_val] at h1
      exact localPhase_piInv_ne_one w h1
  refine ⟨hsurv, hiff, fun hnot => ?_⟩
  rcases hor with hthr | hfail
  · exact (hnot (hiff.mpr hthr)).elim
  · exact hfail

end DominantCarrierDiscovery

section BoundednessAndRankOne

/-- Finite-survival tower testing boundedness `r ^ k ≤ C` along iterates of an eigenvalue
norm `r > 1` (formalizing the rank-1 boundedness obstruction in `HeckeProfiles` §Compare). -/
def BoundedEigenLevel (C r : ℝ) (k : ℕ) : Type :=
  { _u : Unit // r ^ k ≤ C }

def boundedEigenDown (C r : ℝ) (hr : 1 < r) (k : ℕ) :
    BoundedEigenLevel C r (k + 1) → BoundedEigenLevel C r k :=
  fun x => ⟨(), (le_mul_of_one_le_right (pow_nonneg (zero_lt_one.trans hr).le k) hr.le).trans
    (by rw [← pow_succ]; exact x.property)⟩

theorem bounded_eigen_survival_empty (C r : ℝ) (hr : 1 < r) :
    CompleteSurvival.{0, 0} (boundedEigenDown C r hr) ∧
      (∃! d, FirstEmpty (BoundedEigenLevel C r) d) ∧
      ∀ k, stableImage (boundedEigenDown C r hr) k = ∅ := by
  have _ : ∀ k, Finite (BoundedEigenLevel C r k) := fun k => by
    unfold BoundedEigenLevel
    infer_instance
  obtain ⟨hsurv, hor⟩ := complete_survival.{0, 0} (boundedEigenDown C r hr)
  obtain ⟨k, hk⟩ := exists_nat_gt ((C - 1) / (r - 1))
  have hrsub : 0 < r - 1 := sub_pos.mpr hr
  have ha : (-2 : ℝ) ≤ r - 1 := le_trans (by norm_num) (sub_nonneg.mpr hr.le)
  have hbern : 1 + (k : ℝ) * (r - 1) ≤ r ^ k := by
    have h := one_add_mul_le_pow ha k
    rwa [add_sub_cancel] at h
  have hgt : C < r ^ k := by
    have hm : C - 1 < (k : ℝ) * (r - 1) := (div_lt_iff₀ hrsub).mp hk
    linarith
  have hempty : IsEmpty (BoundedEigenLevel C r k) := ⟨fun x => not_le_of_gt hgt x.property⟩
  rcases hor with ⟨⟨t⟩⟩ | hfail
  · exact (hempty.false (t.val k)).elim
  · exact ⟨hsurv, hfail.1, hfail.2⟩

/-- Rank-0 `Eigenform 0 ℚ` closes unconditionally. -/
theorem eigenform_rank_zero : Nonempty (FormsOfAllRanks.Statement.Eigenform 0 ℚ) := by
  refine ⟨⟨fun _ => 1, ∅, fun _ _ => 1, ?_, ?_⟩⟩
  · refine ⟨fun h => by simpa using congrFun h 1, continuous_const, ⟨1, fun _ => by simp⟩,
      fun _ _ => rfl, fun μ _ k hk1 hk2 _ => by omega⟩
  · intro p _
    exact ⟨fun _ _ _ => rfl, fun _ _ j hj1 hj2 _ => by omega⟩

/-- Rank-1 `Eigenform 1 ℚ` closes unconditionally. -/
theorem eigenform_rank_one : Nonempty (FormsOfAllRanks.Statement.Eigenform 1 ℚ) := by
  refine ⟨⟨fun _ => 1, ∅, fun _ _ => 1, ?_, ?_⟩⟩
  · refine ⟨fun h => by simpa using congrFun h 1, continuous_const, ⟨1, fun _ => by simp⟩,
      fun _ _ => rfl, fun μ _ k hk1 hk2 _ => by omega⟩
  · intro p _
    refine ⟨fun _ _ _ => rfl, fun ϖ _ j hj1 hj2 _ => ?_⟩
    have hj : j = 1 := by omega
    subst hj
    have hord : MulAction.orbit (maximalCompact 1 p)
        (QuotientGroup.mk (heckeMatrix (n := 1) ϖ 1) : LocalGL p 1 ⧸ maximalCompact 1 p) =
        {(QuotientGroup.mk (heckeMatrix (n := 1) ϖ 1) : LocalGL p 1 ⧸ maximalCompact 1 p)} := by
      ext x
      rw [MulAction.mem_orbit_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨k, rfl⟩
        have hcomm : (k.val : GL (Fin 1) (LocalField p)) * heckeMatrix ϖ 1 =
            heckeMatrix ϖ 1 * k.val := by
          apply Units.ext; ext i j
          fin_cases i; fin_cases j
          simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_one]
          exact mul_comm _ _
        change QuotientGroup.mk ((k.val : GL (Fin 1) (LocalField p)) * heckeMatrix ϖ 1) =
          QuotientGroup.mk (heckeMatrix ϖ 1)
        rw [hcomm, QuotientGroup.eq, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
        exact (maximalCompact 1 p).inv_mem k.property
      · rintro rfl
        exact ⟨1, by simp⟩
    simp [hord]

/-- All ranks `n ≤ 1` (`n = 0, 1`, where the parabolic unipotent constraint set is empty)
close unconditionally. -/
theorem eigenform_le_one {n : ℕ} (hn : n ≤ 1) :
    Nonempty (FormsOfAllRanks.Statement.Eigenform n ℚ) := by
  interval_cases n
  · exact eigenform_rank_zero
  · exact eigenform_rank_one

/-- Combined Finite Survival + ATG diagnosis on the two extant carriers (`ChallengeSatake.full`
and `SignedResponse.response`): `full P` carries `HasSatake` but fails to cancel on `U_n`
(`¬ IsCuspidal`), while `response` carries `IsCuspidal` + `IsUnramified` but its carrier
`UpperResponse.cell` excludes all nontrivial Hecke sheets at Finite Survival level `1`. -/
theorem carrier_diagnosis {n : ℕ} (hn : 1 < n) {bad : Finset Place} (P : LocalPolyFamily n bad)
    (v : Site bad) :
    (HasSatake (placeSpectrum ℚ v.val) (full P) (param P (placeSpectrum ℚ v.val)) ∧
      ¬ IsCuspidal (full P)) ∧
    (IsCuspidal (response (n := n)) ∧
      (∀ w, IsUnramified w (response (n := n))) ∧
      FirstEmpty (CellHeckeLevel n (placeSpectrum ℚ v.val) n) 1 ∧
      ¬ HasSatake (placeSpectrum ℚ v.val) (response (n := n)) (param P (placeSpectrum ℚ v.val))) :=
  ⟨⟨hasSatake P v, constant_term P hn⟩,
    ⟨response_cuspidal, unramified,
      (cellHecke_survival (placeSpectrum ℚ v.val) n hn.le le_rfl).2.1,
      response_not_hasSatake P (lt_trans zero_lt_one hn) v⟩⟩

end BoundednessAndRankOne

section UniqueMoveSurvival

/-- Finite-survival system of `j`-element diagonal supports passing integral unipotent
compatibility at depth `k` from the identity (`m = 0`). -/
def UnitHeckeMoveLevel (n : ℕ) (w : LocalHecke.Prime) (j k : ℕ) : Type :=
  { I : Finset (Fin n) // I.card = j ∧ ∀ (ed : Edge n) (t : Fin (k + 1)),
    localPhase w ((localPi w).val ^ ((if prev ed ∈ I then (1 : ℤ) else 0) -
      (if ed.val ∈ I then 1 else 0) + (t.val : ℤ))) = 1 }

def unitHeckeMoveDown (n : ℕ) (w : LocalHecke.Prime) (j k : ℕ) :
    UnitHeckeMoveLevel n w j (k + 1) → UnitHeckeMoveLevel n w j k :=
  fun x => ⟨x.1, x.2.1, fun ed t => x.2.2 ed t.castSucc⟩

/-- At the identity (`m = 0`), Finite Survival excludes every subset other than
`{i | i.val < j}` (`glHecke w n j`) and produces a unique surviving `Thread`. -/
theorem dom_unit_step_unique_move (n : ℕ) (w : LocalHecke.Prime) (j : ℕ) (hjn : j ≤ n) :
    let I₀ : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.val < j)
    CompleteSurvival.{0, 0} (unitHeckeMoveDown n w j) ∧
      (∃! _th : Thread (unitHeckeMoveDown n w j), True) ∧
      ∀ (th : Thread (unitHeckeMoveDown n w j)) (k : ℕ), (th.val k).1 = I₀ := by
  intro I₀
  let ind (I : Finset (Fin n)) (i : Fin n) : ℤ := if i ∈ I then 1 else 0
  have hdom0 : Dom (ind I₀) := by
    intro a b hab
    dsimp [ind, I₀]
    by_cases hb : b.val < j
    · have ha : a.val < j := lt_of_le_of_lt hab hb
      simp [ha, hb]
    · by_cases ha : a.val < j <;> simp [ha, hb]
  have hcard0 : I₀.card = j := filter_lt_card n j hjn
  let huniq_lvl : ∀ k, Unique (UnitHeckeMoveLevel n w j k) := fun k =>
    { default := ⟨I₀, hcard0, fun ed t => by
        have hne : (localPi w).val ^ (ind I₀ (prev ed) - ind I₀ ed.val + (t.val : ℤ)) ≠ 0 :=
          zpow_ne_zero _ (localPi w).ne_zero
        refine localPhase_int w ?_
        rw [mem_int_iff_ord_nonneg w hne, ord_zpow]
        have hed := hdom0 (prev ed) ed.val (lt_edge ed).le
        omega⟩
      uniq := fun x => by
        apply Subtype.ext
        have hdom_x : Dom (ind x.1) := by
          rw [dom_iff_edges]
          intro ed
          by_contra hlt
          have h1 := x.2.2 ed ⟨0, Nat.zero_lt_succ k⟩
          have hed_not : prev ed ∉ x.1 := by
            intro hm
            by_cases hed : ed.val ∈ x.1 <;> simp [ind, hm, hed] at hlt
          have hed_in : ed.val ∈ x.1 := by
            by_contra hm
            by_cases hp : prev ed ∈ x.1 <;> simp [ind, hp, hm] at hlt
          have hexp : (if prev ed ∈ x.1 then (1 : ℤ) else 0) -
              (if ed.val ∈ x.1 then 1 else 0) + ((⟨0, Nat.zero_lt_succ k⟩ : Fin (k + 1)).val : ℤ) = -1 := by
            simp [hed_not, hed_in]
          rw [hexp, _root_.zpow_neg_one, ← Units.val_inv_eq_inv_val] at h1
          exact localPhase_piInv_ne_one w h1
        have hsub : x.1 ⊆ I₀ := by
          intro a ha
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ a, ?_⟩
          by_contra hge
          have hle : j ≤ a.val := le_of_not_gt hge
          let pref : Finset (Fin n) := Finset.univ.filter (fun y : Fin n => y.val < a.val + 1)
          have hpref_sub : pref ⊆ x.1 := by
            intro y hy
            have hy_le : y ≤ a := Fin.le_def.mpr (Nat.lt_succ_iff.mp (Finset.mem_filter.mp hy).2)
            have hind := hdom_x y a hy_le
            dsimp [ind] at hind
            rw [if_pos ha] at hind
            by_contra hy_not
            rw [if_neg hy_not] at hind
            omega
          have hpref_card : pref.card = a.val + 1 :=
            filter_lt_card n (a.val + 1) a.isLt
          have hbound := Finset.card_le_card hpref_sub
          rw [hpref_card, x.2.1] at hbound
          omega
        exact Finset.eq_of_subset_of_card_le hsub (by rw [hcard0, x.2.1]) }
  let _ := huniq_lvl
  have _ : ∀ k, Finite (UnitHeckeMoveLevel n w j k) := fun k => inferInstance
  obtain ⟨hsurv, _⟩ := complete_survival.{0, 0} (unitHeckeMoveDown n w j)
  refine ⟨hsurv, ⟨⟨fun k => default, fun _ => Subsingleton.elim _ _⟩, trivial, fun _th _ => ?_⟩, ?_⟩
  · apply Subtype.ext; funext k; exact Subsingleton.elim _ _
  · intro th k
    exact congrArg Subtype.val ((huniq_lvl k).uniq (th.val k))

/-- ATG cell-fill tower paired with `CompleteSurvival`: given base coset profile `A`, step pairs,
and targets, `ATG.unique_fill` determines a unique surviving move thread at every depth. -/
def CellFillLevel {B : Type} [Group B] (K : Subgroup B) [∀ x : B, Fintype (Sheets K x)]
    (A : Cell K → ℂ) (steps : ℕ → B × B) (vals : ℕ → ℂ) (k : ℕ) : Type :=
  ∀ i : Fin k, { a : ℂ //
    combine K (Function.update A (DoubleCoset.mk K K ((steps i.val).1 * (steps i.val).2)) a)
      (steps i.val).1 (steps i.val).2 = vals i.val }

def cellFillDown {B : Type} [Group B] (K : Subgroup B) [∀ x : B, Fintype (Sheets K x)]
    (A : Cell K → ℂ) (steps : ℕ → B × B) (vals : ℕ → ℂ) (k : ℕ) :
    CellFillLevel K A steps vals (k + 1) → CellFillLevel K A steps vals k :=
  fun f i => f i.castSucc

theorem atg_cell_unique_move {B : Type} [Group B] (K : Subgroup B) [∀ x : B, Fintype (Sheets K x)]
    (A : Cell K → ℂ) (steps : ℕ → B × B) (vals : ℕ → ℂ) :
    CompleteSurvival.{0, 0} (cellFillDown K A steps vals) ∧
      (∃! _th : Thread (cellFillDown K A steps vals), True) ∧
      ∀ (th : Thread (cellFillDown K A steps vals)) (i : ℕ),
        (th.val (i + 1) ⟨i, Nat.lt_succ_self i⟩).1 =
          fill K A (steps i).1 (steps i).2 (vals i) := by
  have huniq_step : ∀ i : ℕ, Unique { a : ℂ //
      combine K (Function.update A (DoubleCoset.mk K K ((steps i).1 * (steps i).2)) a)
        (steps i).1 (steps i).2 = vals i } := fun i =>
    let hu := unique_fill K A (steps i).1 (steps i).2 (vals i)
    { default := ⟨hu.exists.choose, hu.exists.choose_spec⟩
      uniq := fun x => Subtype.ext (hu.unique x.2 hu.exists.choose_spec) }
  have _ : ∀ k, Unique (CellFillLevel K A steps vals k) := fun k => Pi.unique
  have _ : ∀ k, Finite (CellFillLevel K A steps vals k) := fun k => inferInstance
  obtain ⟨hsurv, _⟩ := complete_survival.{0, 0} (cellFillDown K A steps vals)
  refine ⟨hsurv, ⟨⟨fun k => default, fun _ => Subsingleton.elim _ _⟩, trivial, fun _th _ => ?_⟩, ?_⟩
  · apply Subtype.ext; funext k; exact Subsingleton.elim _ _
  · intro th i
    exact (fill_update K A (steps i).1 (steps i).2 (vals i) _).mp
      (th.val (i + 1) ⟨i, Nat.lt_succ_self i⟩).2

end UniqueMoveSurvival

#print axioms hecke_orbit_eq_exits_at
#print axioms hecke_orbit_eq_exits
#print axioms cellHecke_survival
#print axioms response_hecke_sum_zero
#print axioms full_hecke_eq_exits
#print axioms response_not_hasSatake
#print axioms dom_iff_survival_thread
#print axioms bounded_eigen_survival_empty
#print axioms eigenform_rank_zero
#print axioms eigenform_rank_one
#print axioms eigenform_le_one
#print axioms carrier_diagnosis
#print axioms dom_unit_step_unique_move
#print axioms atg_cell_unique_move

end
end Foundations.NumberTheory.AbelianSurfaces.PointCounts.CuspidalSurvival