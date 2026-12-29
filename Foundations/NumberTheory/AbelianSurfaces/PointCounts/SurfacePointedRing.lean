import Foundations.NumberTheory.AbelianSurfaces.PointCounts.SurfacePointCounts

/-! Extend a rational point of a finite type affine chart over the
integers by rescaling its generators with a common denominator. -/
namespace Foundations.NumberTheory.AbelianSurfaces.PointCounts
open scoped Classical
noncomputable section

variable {R : Type} [CommRing R] (S : Subalgebra ℤ R) (d : ℕ)

private theorem denominators (s : Finset R)
    (h : Algebra.adjoin ℤ (s : Set R) = ⊤)
    (mul : ∀ a ∈ s, (d : R)*a ∈ S) (r : R) :
    ∃ n : ℕ, (d : R)^n * r ∈ S := by
  have mem : r ∈ Algebra.adjoin ℤ (s : Set R) := h.symm ▸ Algebra.mem_top
  induction mem using Algebra.adjoin_induction with
  | mem x hx => exact ⟨1,by rw [pow_one]; exact mul x hx⟩
  | algebraMap a => exact ⟨0,by rw [pow_zero,one_mul]; exact S.algebraMap_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨n,hn⟩ := hx
    obtain ⟨m,hm⟩ := hy
    refine ⟨n+m,?_⟩
    rw [pow_add,mul_add,mul_comm ((d : R)^n) ((d : R)^m),mul_assoc,mul_comm ((d : R)^m) ((d : R)^n),mul_assoc]
    exact S.add_mem (S.mul_mem (S.pow_mem (S.natCast_mem _) _) hn)
      (S.mul_mem (S.pow_mem (S.natCast_mem _) _) hm)
  | mul x y _ _ hx hy =>
    obtain ⟨n,hn⟩ := hx
    obtain ⟨m,hm⟩ := hy
    refine ⟨n+m,?_⟩
    rw [pow_add,mul_mul_mul_comm]
    exact S.mul_mem hn hm

private theorem same_localization (clear : ∀ r : R, ∃ n : ℕ, (d : R)^n*r ∈ S) :
    IsLocalization.Away (d : S) (Localization.Away (d : R)) := by
  let T := Localization.Away (d : R)
  have compat (x : S) : algebraMap S T x = algebraMap R T (x.val) := rfl
  have cd : ((d : S) : R) = (d : R) := map_natCast S.val d
  apply IsLocalization.Away.mk
  · rw [compat,cd]
    exact IsLocalization.Away.algebraMap_isUnit _
  · intro t
    obtain ⟨r,n,h⟩ : ∃ r : R, ∃ n : ℕ,
        t * algebraMap R T ((d : R)^n) = algebraMap R T r :=
      ⟨_,_,IsLocalization.Away.sec_spec (d : R) t⟩
    obtain ⟨k,hk⟩ := clear r
    refine ⟨n+k,⟨_,hk⟩,?_⟩
    rw [compat,compat,cd,pow_add,← map_pow,← mul_assoc,h,
      ← map_pow,← map_mul,mul_comm r]
  intro a b h
  rw [compat,compat] at h
  obtain ⟨⟨_,k,rfl⟩,hk⟩ := IsLocalization.exists_of_eq (M := Submonoid.powers (d : R)) h
  exact ⟨k,Subtype.ext (by simpa only [Subalgebra.coe_mul,Subalgebra.coe_pow,
    cd] using hk)⟩

private theorem integral_eval (f : R →+* ℚ) (s : Finset R)
    (ints : ∀ x ∈ s, ∃ z : ℤ, f x = z) :
    ∃ g : ↥(Algebra.adjoin ℤ (s : Set R)) →+* ℤ, ∀ x, f x.val = ↑(g x) := by
  let U := Algebra.adjoin ℤ (s : Set R)
  have e (x : U) : ∃ z : ℤ, f x.val = z := by
    obtain ⟨x,hx⟩ := x
    change ∃ z : ℤ, f x = z
    induction hx using Algebra.adjoin_induction with
    | mem x h => exact ints x h
    | algebraMap a => exact ⟨a,by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a,ha⟩ := hx
      obtain ⟨b,hb⟩ := hy
      exact ⟨a+b,by rw [map_add,ha,hb,Int.cast_add]⟩
    | mul x y _ _ hx hy =>
      obtain ⟨a,ha⟩ := hx
      obtain ⟨b,hb⟩ := hy
      exact ⟨a*b,by rw [map_mul,ha,hb,Int.cast_mul]⟩
  choose g h using e
  refine ⟨{ toFun := g
            map_zero' := Int.cast_injective (α := ℚ) ?_
            map_one' := Int.cast_injective (α := ℚ) ?_
            map_add' := fun x y => Int.cast_injective (α := ℚ) ?_
            map_mul' := fun x y => Int.cast_injective (α := ℚ) ?_ },h⟩
  all_goals simp only [Int.cast_zero,Int.cast_one,Int.cast_add,Int.cast_mul,← h,
    Subalgebra.coe_zero,Subalgebra.coe_one,Subalgebra.coe_add,Subalgebra.coe_mul,
    map_zero,map_one,map_add,map_mul]

theorem pointed_ring [Algebra.FiniteType ℤ R] (f : R →+* ℚ) :
    ∃ (d : ℕ) (S : Subalgebra ℤ R), 0 < d ∧ Algebra.FiniteType ℤ S ∧
      (∃ g : S →+* ℤ, ∀ x, f x.val = ↑(g x)) ∧ IsLocalization.Away (d : S) (Localization.Away (d : R)) := by
  obtain ⟨s,hs⟩ := (inferInstance : Algebra.FiniteType ℤ R).out
  let m (r : R) := (f r).den
  let D := ∏ r ∈ s, m r
  let t := s.image (fun r => (D : R)*r)
  let B := Algebra.adjoin ℤ (t : Set R)
  refine ⟨D,B,Finset.prod_pos (fun r _ => (f r).den_pos),
    B.fg_iff_finiteType.mp (Subalgebra.fg_adjoin_finset _),integral_eval f t ?_,
    same_localization B D (denominators B D s hs ?_)⟩
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨k,hk⟩ := (show (f a).den ∣ D from Finset.dvd_prod_of_mem m ha)
    refine ⟨(f a).num * k,?_⟩
    rw [map_mul,map_natCast,hk,Nat.cast_mul,mul_comm _ (f a),← mul_assoc,
      Rat.mul_den_eq_num,Int.cast_mul,Int.cast_natCast]
  exact fun x hx => Algebra.subset_adjoin (Finset.mem_image_of_mem _ hx)

#print axioms pointed_ring
end
end Foundations.NumberTheory.AbelianSurfaces.PointCounts
