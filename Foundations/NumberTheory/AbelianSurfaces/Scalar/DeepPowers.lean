/- Ravel Project, various models
The initial form of a unipotent lift on restriction to a finite extension.
All divisions take place after passing to the fraction field. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.ResidualPacket
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open Matrix Betti Finset
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem divide_reduction (X : Four ℤ_[p]) (h : X.map (residueMap p) = 0) :
    ∃ Y : Four ℤ_[p], X = (p : ℤ_[p]) • Y := by
  have each (i j : Index) : (p : ℤ_[p]) ∣ X i j := by
    have z : residueMap p (X i j) = 0 := congrFun (congrFun h i) j
    have e : PadicInt.toZModPow 1 (X i j) = 0 :=
      (ZMod.ringEquivCongr (pow_one p)).injective (z.trans (map_zero _).symm)
    rw [← RingHom.mem_ker,PadicInt.ker_toZModPow,pow_one,Ideal.mem_span_singleton] at e
    exact e
  choose Y hy using each
  exact ⟨Y,Matrix.ext fun i j => hy i j⟩

private theorem higher_terms (hp : 5 ≤ p) (X : Four ℤ_[p])
    (h : X ^ 2 = 0 ∨ ∃ Y : Four ℤ_[p], X^2 = (p : ℤ_[p]) • Y)
    (t : ℤ_[p]) (k : ℕ) (lo : 2 ≤ k) (hi : k ≤ p) :
    ∃ Z : Four ℤ_[p], (t • X)^k * (p.choose k : Four ℤ_[p]) =
      ((p : ℤ_[p]) * t) • ((p : ℤ_[p]) • Z) := by
  obtain ⟨Y,hY⟩ : ∃ Y : Four ℤ_[p], X^2 = (p : ℤ_[p]) • Y := by
    rcases h with h|h
    · exact ⟨0,by rw [h,smul_zero]⟩
    exact h
  have scale (B : Four ℤ_[p]) (he : X^k * (p.choose k : Four ℤ_[p]) =
      (p : ℤ_[p]) • ((p : ℤ_[p]) • B)) :
      (t • X)^k * (p.choose k : Four ℤ_[p]) =
      ((p : ℤ_[p]) * t) • ((p : ℤ_[p]) • (t^(k-1) • B)) := by
    rw [smul_pow,smul_mul_assoc,he,smul_smul,smul_smul,smul_smul,smul_smul]
    congr 1
    conv => lhs; rw [show t^k = t^(k-1)*t by rw [← pow_succ,Nat.sub_add_cancel (by omega)]]
    ring
  rcases hi.eq_or_lt with rfl|lt
  · refine ⟨_,scale (Y * Y * X^(k-4)) ?_⟩
    rw [Nat.choose_self,Nat.cast_one,mul_one]
    rw [show X^k = X^(2+2+(k-4)) from congrArg (X^·) (by omega),pow_add,pow_add,hY]
    rw [smul_mul_assoc,mul_smul_comm,smul_mul_assoc,smul_mul_assoc]
  obtain ⟨m,hm⟩ := (Fact.out : p.Prime).dvd_choose_self (by omega : k ≠ 0) lt
  refine ⟨_,scale (Y * X^(k-2) * (m : Four ℤ_[p])) ?_⟩
  rw [hm,Nat.cast_mul,← mul_assoc,← Nat.cast_comm p (X^k),← nsmul_eq_mul,← Nat.cast_smul_eq_nsmul ℤ_[p]]
  conv => lhs; rw [show k = 2+(k-2) by omega,pow_add,hY]
  simp only [smul_mul_assoc]

theorem power_step (hp : 5 ≤ p) (X : Four ℤ_[p])
    (h : (X.map (residueMap p))^2 = 0) (t : ℤ_[p]) :
    ∃ Y : Four ℤ_[p], (1 + t • X)^p = 1 + ((p : ℤ_[p])*t) • Y ∧
      Y.map (residueMap p) = X.map (residueMap p) := by
  have div := divide_reduction (X^2) (by
    change (residueMap p).mapMatrix (X^2) = 0
    rw [map_pow]; exact h)
  let term (k : ℕ) := (t • X)^k * (p.choose k : Four ℤ_[p])
  have tail : ∃ Z : Four ℤ_[p], (∑ i ∈ range (p-1), term (i+1+1)) =
      ((p : ℤ_[p])*t) • ((p : ℤ_[p]) • Z) := by
    have aux (i) (hi : i ∈ range (p-1)) := higher_terms hp X (Or.inr div) t (i+1+1)
      (by omega) (by simp only [mem_range] at hi; omega)
    choose! Z hz using aux
    refine ⟨∑ i ∈ range (p-1), Z i, ?_⟩
    rw [Finset.smul_sum,Finset.smul_sum]
    exact sum_congr rfl hz
  obtain ⟨Z,hZ⟩ := tail
  refine ⟨X + (p : ℤ_[p]) • Z,?_,?_⟩
  · rw [add_comm,(Commute.one_right _).add_pow]
    simp only [one_pow,mul_one]
    change (∑ k ∈ range (p+1), term k) = _
    rw [sum_range_succ',show range p = range (p-1+1) by rw [Nat.sub_add_cancel (by omega)],
      sum_range_succ',hZ]
    have e : term 1 = ((p : ℤ_[p])*t) • X := by
      simp only [term,pow_one,Nat.choose_one_right,← Nat.cast_comm,← nsmul_eq_mul,
        ← Nat.cast_smul_eq_nsmul ℤ_[p],smul_smul]
    rw [zero_add,e,show term 0 = 1 by simp [term],smul_add]
    abel
  · ext i j
    simp [Matrix.map_apply]

theorem deep_power (hp : 5 ≤ p) (A : Four ℤ_[p])
    (h : (A.map (residueMap p) - 1)^2 = 0) (d : ℕ) :
    ∃ Y : Four ℤ_[p], A^(p^d) = 1 + ((p : ℤ_[p])^d) • Y ∧
      Y.map (residueMap p) = A.map (residueMap p) - 1 := by
  induction d with
  | zero =>
    refine ⟨A-1,by simp,?_⟩
    exact (residueMap p).mapMatrix.map_sub A 1 |>.trans
      (by rw [map_one])
  | succ d ih =>
    obtain ⟨X,hx,rx⟩ := ih
    obtain ⟨Y,hy,ry⟩ := power_step hp X (by rw [rx,h]) ((p : ℤ_[p])^d)
    exact ⟨Y,by rw [pow_succ,pow_mul,hx,hy,pow_succ'],ry.trans rx⟩
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
