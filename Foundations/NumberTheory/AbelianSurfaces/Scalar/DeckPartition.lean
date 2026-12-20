/- Ravel Project, various models
Two readings of an affine chart over the same invariant point are
locally translates, even for target rings with nilpotents. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.OrbitFlat
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
noncomputable section
variable {G B S : Type} [CommRing B] [CommRing S] [Group G] [MulSemiringAction G B]

theorem partition_weights [Fintype G] (free : ∀ g : G, g ≠ 1 → differenceIdeal B g = ⊤)
    (f h : B →+* S) (agree : ∀ b : FixedPoints.subring B G, f b = h b) :
    ∃ c : G → S, (∑ g, c g) = 1 ∧
      ∀ g x, c g * f x = c g * h (g • x) := by
  classical
  obtain ⟨I,fi,a,b,delta⟩ := translation_delta free
  let c (g : G) := ∑ i, f (a i) * h (g • b i)
  have expand (x : B) : ∑ g : G, c g * h (g • x) = f x := by
    calc
      _ = ∑ i, f (a i) * h (deckTrace (G := G) (b i*x)).val := by
        simp only [c,deckTrace,Finset.sum_mul,map_sum,Finset.mul_sum,smul_mul',map_mul,mul_assoc]
        rw [Finset.sum_comm]
      _ = f (∑ i, a i * (deckTrace (G := G) (b i*x)).val) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [← agree,map_mul]
      _ = f x := by
        apply congrArg f
        simp only [deckTrace,smul_mul',Finset.mul_sum,← mul_assoc]
        rw [Finset.sum_comm]
        simp_rw [← Finset.sum_mul,delta]
        simp
  have dual (k g : G) : ∑ i, h (g • a i) * h (k • b i) = if g = k then 1 else 0 := by
    have r := congrArg (fun t => h (g • t)) (delta (g⁻¹*k))
    simp only [Finset.smul_sum,smul_mul',← mul_smul,mul_inv_cancel_left,map_sum,map_mul] at r
    rw [r]
    by_cases e : g = k
    · subst k; simp
    · rw [if_neg (fun h => e (inv_mul_eq_one.mp h)),if_neg e,smul_zero,map_zero]
  refine ⟨c,by simpa using expand 1,fun g x => ?_⟩
  let D (k : G) := c k * f x - c k * h (k • x)
  have zero (y : B) : ∑ k, D k * h (k • y) = 0 := by
    simp only [D,sub_mul,Finset.sum_sub_distrib]
    have z := expand (x*y)
    simp only [smul_mul',map_mul,← mul_assoc] at z
    rw [z,sub_eq_zero,← expand y,Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have z : ∑ k, D k * (∑ i, h (g • a i) * h (k • b i)) = 0 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i _
    simp_rw [mul_left_comm (D _) (h (g • a i)),← Finset.mul_sum,zero,mul_zero]
  simp only [dual] at z
  simpa [D,sub_eq_zero] using z
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
