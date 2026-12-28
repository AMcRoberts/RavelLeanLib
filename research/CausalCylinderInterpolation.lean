import research.CausalCylinderLines
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Group.ForwardDiff

namespace NativePisotInterface.Singular.Past.Wilson.Orbit
open MeasureTheory Filter Topology YangMills Foundations.Substitutions.WilsonTick
open CloverNative Bands Bands.Wordwise CloverNative.Assembly
open scoped Classical
noncomputable section
namespace MeshInterpolation
open Finset Polynomial
variable {d : ℕ}

def separation (d : ℕ) (v : ℕ → ℝ) (i : ℕ) :=
  ∏ j ∈ (range d).erase i, |v i - v j|

theorem basis_value (v : ℕ → ℝ) (x : ℝ) (i : ℕ) :
    |(Lagrange.basis (range d) v i).eval x| =
      (∏ j ∈ (range d).erase i, |x - v j|) / separation d v i := by
  simp only [Lagrange.basis,Lagrange.basisDivisor,eval_prod,eval_mul,eval_C,eval_sub,eval_X,
    abs_prod,abs_mul,abs_inv,prod_mul_distrib,prod_inv_distrib,separation,div_eq_mul_inv]
  exact mul_comm _ _

theorem origin_weight (dp : 0 < d) (v : ℕ → ℝ) (x : ℝ) (c : ℕ)
    (near : ∀ j ∈ (range d).erase c, (d:ℝ)*|x-v c| ≤ |v c-v j|) :
    (∏ j ∈ (range d).erase c, |x-v j|) ≤ Real.exp 1 * separation d v c := by
  have dn : 0 < (d:ℝ) := Nat.cast_pos.mpr dp
  let J := (range d).erase c
  have gain : Real.exp (d:ℝ)⁻¹ ^ J.card ≤ Real.exp 1 := by
    rw [← Real.exp_nat_mul,Real.exp_le_exp]
    exact (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr ((card_le_card (erase_subset c (range d))).trans_eq (card_range d)))
      (inv_nonneg.mpr dn.le)).trans_eq (mul_inv_cancel₀ dn.ne')
  have each (j) (hj : j ∈ J) : |x-v j| ≤ Real.exp (d:ℝ)⁻¹ * |v c-v j| := by
    have lo : |x-v c| ≤ (d:ℝ)⁻¹ * |v c-v j| :=
      (le_inv_mul_iff₀ dn).mpr (near j hj)
    refine (abs_sub_le x (v c) (v j)).trans ?_
    refine (add_le_add_left lo _).trans ?_
    rw [← add_one_mul]
    exact mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (abs_nonneg _)
  have bound := prod_le_prod (s := J) (fun _ _ => abs_nonneg _) each
  rw [prod_mul_distrib,prod_const] at bound
  exact bound.trans (mul_le_mul_of_nonneg_right gain (prod_nonneg fun _ _ => abs_nonneg _))

theorem stable_basis (dp : 0 < d) {v : ℕ → ℝ} (inj : Set.InjOn v (range d))
    {c : ℕ} (hc : c ∈ range d) (least : ∀ i ∈ range d, separation d v c ≤ separation d v i)
    {x : ℝ} (near : ∀ j ∈ (range d).erase c, (d:ℝ)*|x-v c| ≤ |v c-v j|) :
    (∑ i ∈ range d, |(Lagrange.basis (range d) v i).eval x|) ≤ 3 * Real.exp 1 := by
  let A (i : ℕ) := ∏ j ∈ (range d).erase i, |x-v j|
  have den (i) (hi : i ∈ range d) : 0 < separation d v i := by
    unfold separation
    apply prod_pos
    intro j hj
    obtain ⟨ne,mem⟩ := mem_erase.mp hj
    exact abs_pos.mpr (sub_ne_zero.mpr (fun e => ne (inj hi mem e).symm))
  have top : A c ≤ Real.exp 1 * separation d v c := origin_weight dp v x c near
  have off (i) (hi : i ∈ (range d).erase c) :
      |(Lagrange.basis (range d) v i).eval x| ≤ 2 * Real.exp 1 / d := by
    obtain ⟨ne,mem⟩ := mem_erase.mp hi
    have same : A i * |x-v i| = A c * |x-v c| :=
      (prod_erase_mul _ _ mem).trans (prod_erase_mul _ _ hc).symm
    have gap : 0 < |v c - v i| :=
      abs_pos.mpr (sub_ne_zero.mpr fun e => ne (inj hc mem e).symm)
    have dist : |v c - v i| ≤ 2 * |x-v i| := by
      have one : |x-v c| ≤ |x-v i| := by
        by_cases small : 2 ≤ d
        · have two : (2:ℝ) ≤ d := by exact_mod_cast small
          have u := (mul_le_mul_of_nonneg_right two (abs_nonneg _)).trans (near i hi)
          have t := u.trans (abs_sub_le (v c) x (v i))
          rw [two_mul,abs_sub_comm (v c)] at t
          exact le_of_add_le_add_left t
        have := mem_range.mp mem
        have := mem_range.mp hc
        omega
      rw [two_mul]
      refine (abs_sub_le (v c) x (v i)).trans (add_le_add_left ?_ _)
      rwa [abs_sub_comm]
    have pos : 0 < |x-v i| := pos_of_mul_pos_right (gap.trans_le dist) zero_le_two
    have dn := Nat.cast_pos (α := ℝ) |>.mpr dp
    rw [basis_value,div_le_div_iff₀ (den i mem) dn]
    apply le_of_mul_le_mul_right _ pos
    change A i * _ * _ ≤ _
    rw [mul_right_comm,same]
    calc
      _ ≤ (Real.exp 1 * separation d v i) * ((d:ℝ)*|x-v c|) := by
        rw [mul_comm (d:ℝ),← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (top.trans (mul_le_mul_of_nonneg_left (least i mem) (Real.exp_pos _).le))
          (abs_nonneg _)) dn.le
      _ ≤ (Real.exp 1 * separation d v i) * (2*|x-v i|) :=
        mul_le_mul_of_nonneg_left ((near i hi).trans dist)
          (mul_nonneg (Real.exp_pos _).le (den i mem).le)
      _ = _ := by ring
  rw [← add_sum_erase _ _ hc,basis_value]
  have main := (div_le_iff₀ (den c hc)).mpr top
  have rest := sum_le_sum off
  rw [sum_const,nsmul_eq_mul] at rest
  have up := (Nat.cast_le (α := ℝ)).mpr ((card_le_card (erase_subset c (range d))).trans_eq (card_range d))
  have dn := Nat.cast_pos (α := ℝ) |>.mpr dp
  exact (add_le_add main (rest.trans ((mul_le_mul_of_nonneg_right up (by positivity)).trans_eq
    (mul_div_cancel₀ _ dn.ne')))).trans_eq (by ring)

theorem polynomial_bound (dp : 0 < d) {v : ℕ → ℝ} (inj : Set.InjOn v (range d))
    {c : ℕ} (hc : c ∈ range d) (least : ∀ i ∈ range d, separation d v c ≤ separation d v i)
    {x : ℝ} (near : ∀ j ∈ (range d).erase c, (d:ℝ)*|x-v c| ≤ |v c-v j|)
    (P : ℝ[X]) (degree : P.degree < (d:ℕ)) {K : ℝ} (kp : 0 ≤ K)
    (small : ∀ i ∈ range d, |P.eval (v i)| ≤ K) :
    |P.eval x| ≤ K * (3 * Real.exp 1) := by
  have deg : P.degree < ((range d).card:WithBot ℕ) := by rwa [card_range]
  have e := congrArg (eval x) (Lagrange.eq_interpolate inj deg)
  rw [Lagrange.interpolate_apply,eval_finsetSum] at e
  rw [e]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (stable_basis dp inj hc least near) kp)
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [eval_mul,eval_C,abs_mul]
  exact mul_le_mul_of_nonneg_right (small i hi) (abs_nonneg _)

theorem on_polynomial (P : ℝ[X]) (d j : ℕ) :
    traceDiff (fun n : ℕ => P.eval (n:ℝ)) d j =
      (-1:ℝ)^d * (fwdDiff (1:ℝ))^[d] P.eval (j:ℝ) := by
  induction d generalizing j with
  | zero => simp [traceDiff]
  | succ d ih =>
    rw [traceDiff.eq_2,ih,ih,Function.iterate_succ_apply',fwdDiff,pow_succ,Nat.cast_succ]
    ring

theorem zero_prefix (f : ℕ → ℝ) (d R : ℕ) {B : ℝ} (bn : 0 ≤ B)
    (zero : ∀ j < d, f j = 0) (dif : ∀ j ≤ R, |traceDiff f d j| ≤ B) :
    ∀ j ≤ R, |f j| ≤ (R:ℝ)^d*B := by
  induction d generalizing f with
  | zero => simpa only [traceDiff,pow_zero,one_mul] using dif
  | succ d ih =>
    have start : ∀ j < d, traceDiff f 1 j = 0 := fun j hj => by
      simp only [traceDiff,zero _ (Nat.lt_succ_of_lt hj),zero _ (Nat.succ_lt_succ hj),sub_self]
    have iden (k j : ℕ) : traceDiff (traceDiff f 1) k j = traceDiff f (k+1) j := by
      induction k generalizing j with
      | zero => rfl
      | succ k rec => rw [traceDiff.eq_2,rec,rec,traceDiff.eq_2 (k := k+1)]
    have point := ih (traceDiff f 1) start (fun j hj => by rw [iden]; exact dif j hj)
    intro j hj
    have eq : ∑ l ∈ range j, traceDiff f 1 l = -f j := by
      change ∑ l ∈ range j, (f l - f (l+1)) = _
      rw [sum_range_sub',zero 0 (Nat.succ_pos _),zero_sub]
    rw [← abs_neg (f j),← eq,pow_succ',mul_assoc]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have cost := sum_le_sum (s := range j) (fun l hl => point l ((mem_range.mp hl).le.trans hj))
    rw [sum_const,card_range,nsmul_eq_mul] at cost
    exact cost.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) (by positivity))

theorem interpolate_path (f : ℕ → ℝ) (dp : 0 < d) (R : ℕ) {B : ℝ} (bn : 0 ≤ B)
    (dif : ∀ j ≤ R, |traceDiff f d j| ≤ B) :
    ∃ P : ℝ[X], P.degree < (d:ℕ) ∧
      ∀ j ≤ R, |f j - P.eval (j:ℝ)| ≤ (R:ℝ)^d*B := by
  let v := fun j : ℕ => (j:ℝ)
  have inj : Set.InjOn v (range d) := fun _ _ _ _ eq => Nat.cast_injective (R := ℝ) eq
  let P := Lagrange.interpolate (range d) v f
  have degree := Lagrange.degree_interpolate_lt f inj
  rw [card_range] at degree
  have deg : P.natDegree < d := by
    by_cases h : P = 0
    · simpa [h] using dp
    exact (natDegree_lt_iff_degree_lt h).mpr degree
  refine ⟨P,degree,zero_prefix (fun j => f j - P.eval (j:ℝ)) d R bn ?_ ?_⟩
  · intro j hj
    exact sub_eq_zero.mpr (Lagrange.eval_interpolate_at_node f inj (mem_range.mpr hj)).symm
  intro j hj
  rw [Orbit.traceDiff_sub f (fun n : ℕ => P.eval (n:ℝ)),on_polynomial,
    Polynomial.fwdDiff_iter_eq_zero_of_degree_lt deg,Pi.zero_apply,mul_zero,sub_zero]
  exact dif j hj

variable {W R i H : ℕ}

def gridNode (H base s j : ℕ) := base + s + H*j

theorem residue_grid (base : ℕ) (J : Finset ℕ) (few : J.card < W) (le : W ≤ H) :
    ∃ s < W, ∀ j ∈ range d, gridNode H base s j ∉ J := by
  by_contra! bad
  have hits (s : Fin W) := bad s.val s.isLt
  choose j _ mem using hits
  let f := fun s : Fin W => (⟨_,mem s⟩ : ↥J)
  have fi : Function.Injective f := by
    intro a b eq
    have same : gridNode H base a.val (j a) = gridNode H base b.val (j b) :=
      congrArg Subtype.val eq
    unfold gridNode at same
    rw [Nat.add_assoc,Nat.add_assoc] at same
    have modEq := congrArg (fun t => t % H) (Nat.add_left_cancel same)
    rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (a.isLt.trans_le le),Nat.mod_eq_of_lt (b.isLt.trans_le le)] at modEq
    exact Fin.ext modEq
  have contra := Fintype.card_le_of_injective f fi
  rw [Fintype.card_fin,Fintype.card_coe] at contra
  exact few.not_ge contra

theorem lattice_gap (i j H base s : ℕ) (ne : i ≠ j) :
    (H:ℝ) ≤ |(gridNode H base s i:ℝ) - gridNode H base s j| := by
  have up (a b : ℕ) (ab : a < b) :
      (H:ℝ) ≤ (gridNode H base s b:ℝ) - gridNode H base s a := by
    rw [le_sub_iff_add_le']
    exact_mod_cast (show gridNode H base s a + H ≤ gridNode H base s b by
      unfold gridNode
      rw [Nat.add_assoc,← Nat.mul_succ]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ ab) _)
  rcases lt_or_gt_of_ne ne with lt|gt
  · rw [abs_sub_comm]
    exact (up _ _ lt).trans (le_abs_self _)
  exact (up _ _ gt).trans (le_abs_self _)

/-- A single shift has no exceptional sample in any of the d blocks.
Its selected node stays near the original index i. -/
theorem stable_grid (dp : 0 < d) (J : Finset ℕ) (few : J.card < W)
    (lo : d*(d*W) ≤ i) (hi : i+d*(d*W) ≤ R) :
    ∃ v : ℕ → ℕ, ∃ c ∈ range d, (∀ j ∈ range d, v j ≤ R ∧ v j ∉ J) ∧
      Set.InjOn (fun j => (v j:ℝ)) (range d) ∧
      (∀ j ∈ range d, separation d (fun l => (v l:ℝ)) c ≤ separation d (fun l => (v l:ℝ)) j) ∧
      ∀ j ∈ (range d).erase c, (d:ℝ)*|(i:ℝ) - v c| ≤ |(v c:ℝ)-v j| := by
  let H := d*W
  have wh : W ≤ H := Nat.le_mul_of_pos_left _ dp
  have hp := (Nat.zero_le J.card).trans_lt (few.trans_le wh)
  obtain ⟨c,hc,least⟩ := exists_min_image (range d)
    (separation d (fun j => ((H*j:ℕ):ℝ))) (nonempty_range_iff.mpr dp.ne')
  have ci : H*c ≤ i := (Nat.mul_le_mul_left H (mem_range.mp hc).le).trans
    ((Nat.mul_comm H d).trans_le lo)
  let base := i-H*c
  obtain ⟨s,sw,clean⟩ := residue_grid (d := d) base J few wh
  let v := gridNode H base s
  have eq (j) : separation d (fun l => (v l:ℝ)) j =
      separation d (fun l => ((H*l:ℕ):ℝ)) j := by
    unfold separation
    refine prod_congr rfl fun l _ => ?_
    simp only [v,gridNode,Nat.cast_add,add_sub_add_left_eq_sub]
  refine ⟨v,c,hc,fun j hj => ⟨?_,clean j hj⟩,?_,?_,?_⟩
  · have step := Nat.mul_le_mul_left H (show j+1 ≤ d from mem_range.mp hj)
    rw [Nat.mul_succ,Nat.mul_comm H d] at step
    change i+d*H ≤ R at hi
    unfold v gridNode base
    omega
  · intro a _ b _ same
    have e : v a = v b := Nat.cast_injective (R := ℝ) same
    exact Nat.eq_of_mul_eq_mul_left hp (Nat.add_left_cancel e)
  · intro j hj
    rw [eq,eq]
    exact least j hj
  intro j hj
  have here : v c = i+s := by unfold v gridNode base; omega
  refine le_trans ?_ (lattice_gap c j H base s (mem_erase.mp hj).1.symm)
  change (d:ℝ)*|(i:ℝ) - (v c:ℝ)| ≤ _
  rw [here,Nat.cast_add,sub_add_cancel_left,abs_neg,abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast (show d*s ≤ H from Nat.mul_le_mul_left d sw.le)

theorem recover (f : ℕ → ℝ) (dp : 0 < d) (J : Finset ℕ) (few : J.card < W)
    (lo : d*(d*W) ≤ i) (hi : i+d*(d*W) ≤ R)
    {K B : ℝ} (kp : 0 ≤ K) (bn : 0 ≤ B) (cost : (R:ℝ)^d * B ≤ 1)
    (small : ∀ j ≤ R, j ∉ J → |f j| ≤ K)
    (dif : ∀ j ≤ R, |traceDiff f d j| ≤ B) :
    |f i| ≤ 1+(K+1)*(3*Real.exp 1) := by
  obtain ⟨v,c,hc,clean,inj,least,near⟩ := stable_grid dp J few lo hi
  obtain ⟨P,deg,err⟩ := interpolate_path f dp R bn dif
  have low (j) (hj : j ∈ range d) : |P.eval (v j:ℝ)| ≤ K+1 := by
    obtain ⟨le,out⟩ := clean j hj
    have b := abs_add_le (f (v j)) (P.eval (v j:ℝ) - f (v j))
    rw [add_sub_cancel,abs_sub_comm] at b
    exact b.trans (add_le_add (small _ le out) ((err _ le).trans cost))
  have b := abs_add_le (f i - P.eval (i:ℝ)) (P.eval (i:ℝ))
  rw [sub_add_cancel] at b
  exact b.trans (add_le_add ((err i ((Nat.le_add_right _ _).trans hi)).trans cost)
    (polynomial_bound dp inj hc least near P deg (by positivity) low))

theorem translated_diff (f : ℕ → ℝ) (b d j : ℕ) :
    traceDiff (fun a => f (b+a)) d j = traceDiff f d (b+j) := by
  induction d generalizing j with
  | zero => rfl
  | succ d ih => rw [traceDiff.eq_2,ih,ih,traceDiff.eq_2 f,add_assoc]

def ceiling (K : ℝ) := 2*(1+(K+1)*(3*Real.exp 1))

theorem center_complex {M : ℕ} (f : ℕ → ℂ) (dp : 0 < d) (J : Finset ℕ) (few : J.card < W)
    (room : d*(d*W) ≤ M) {K B : ℝ} (kp : 0 ≤ K) (bn : 0 ≤ B)
    (cost : ((2*(d*(d*W)):ℕ):ℝ)^d * B ≤ 1)
    (small : ∀ j ∈ Icc (M-d*(d*W)) (M+d*(d*W)), j ∉ J → ‖f j‖ ≤ K)
    (dif : ∀ j ∈ Icc (M-d*(d*W)) (M+d*(d*W)),
      |traceDiff (fun a => (f a).re) d j| ≤ B ∧
      |traceDiff (fun a => (f a).im) d j| ≤ B) :
    ‖f M‖ ≤ ceiling K := by
  let h := d*(d*W)
  let b := M-h
  let T := J.image (fun j => j-b)
  have win (j : ℕ) (le : j ≤ 2*h) : b+j ∈ Icc (M-h) (M+h) := by
    change h ≤ M at room
    unfold b
    rw [mem_Icc]
    omega
  have part (π : ℂ → ℝ) (cap : ∀ z, |π z| ≤ ‖z‖)
      (bd : ∀ j ∈ Icc (M-h) (M+h), |traceDiff (fun a => π (f a)) d j| ≤ B) :
      |π (f M)| ≤ 1+(K+1)*(3*Real.exp 1) := by
    have fits : T.card < W := card_image_le.trans_lt few
    have inside (j) (le : j ≤ 2*h) (out : j ∉ T) : |π (f (b+j))| ≤ K := by
      apply (cap _).trans
      refine small _ (win j le) (fun mem => out ?_)
      exact mem_image.mpr ⟨b+j,mem,Nat.add_sub_cancel_left _ _⟩
    have q := recover (fun j => π (f (b+j))) dp T fits (i := h) le_rfl
      (R := 2*h) (two_mul h).symm.le kp bn cost inside (fun j le =>
        by rw [translated_diff (fun a => π (f a))]; exact bd _ (win j le))
    rwa [show b+h = M from Nat.sub_add_cancel room] at q
  rw [ceiling,two_mul]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans
    (add_le_add (part _ Complex.abs_re_le_norm (fun j hj => (dif j hj).1))
      (part _ Complex.abs_im_le_norm (fun j hj => (dif j hj).2)))
end MeshInterpolation

end
end NativePisotInterface.Singular.Past.Wilson.Orbit

#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.MeshInterpolation.stable_basis
#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.MeshInterpolation.interpolate_path
#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.MeshInterpolation.stable_grid
#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.MeshInterpolation.recover
#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.MeshInterpolation.center_complex
