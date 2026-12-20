/- Ravel Project, various models
Source: Modularity of abelian surfaces over Q (11 December 2026), scalar-two
Taylor return, source label prop:scalar-two-taylor-return. See docs/AbelianSurfaces.md.
The successive rank-one elimination below replaces the two bordered-minor
constructions by a single division-free operation on a larger source. -/
import Mathlib

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar
open Matrix
noncomputable section
variable {R K : Type*} [CommRing R] [IsDomain R] [CommRing K]
  {ι α β : Type*} [Fintype ι]

def readRow (φ : R →+* K) (u : ι → R) (x : ι → K) : K := (φ ∘ u) ⬝ᵥ x

/-- A common kernel parametrization over an integral domain. Over every
specialization the columns are still solutions. On a principal open they
span all solutions. The specializations need not be reduced. -/
theorem eliminate (A : α → ι → R) (s : Finset α) :
    ∃ (d : R) (P : ι → ι → R), d ≠ 0 ∧
      (∀ a ∈ s, ∀ j, A a ⬝ᵥ P j = 0) ∧
      ∀ (φ : R →+* K) (x : ι → K), (∀ a ∈ s, readRow φ (A a) x = 0) →
        ∀ z : ι → R, readRow φ (fun j => z ⬝ᵥ P j) x = φ d * readRow φ z x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1,fun j => Pi.single j 1,one_ne_zero,by simp,?_⟩
    intro φ x _ z
    simp
  | @insert a s _ ih =>
    obtain ⟨d,P,hd,hP,h⟩ := ih
    by_cases zero : ∀ j, A a ⬝ᵥ P j = 0
    · refine ⟨d,P,hd,?_,fun φ x v => h φ x (fun b hb => v b (Finset.mem_insert_of_mem hb))⟩
      intro b hb
      rcases Finset.mem_insert.mp hb with rfl|m
      · exact zero
      · exact hP b m
    push Not at zero
    obtain ⟨k,hk⟩ := zero
    let p := A a ⬝ᵥ P k
    refine ⟨p*d,fun j => p • P j - (A a ⬝ᵥ P j) • P k,mul_ne_zero hk hd,?_,?_⟩
    · intro b hb j
      rw [dotProduct_sub,dotProduct_smul,dotProduct_smul]
      rcases Finset.mem_insert.mp hb with rfl|m
      · simp [p,mul_comm]
      · simp [hP b m]
    intro φ x v z
    have f := h φ x (fun b hb => v b (Finset.mem_insert_of_mem hb))
    have kill := f (A a)
    rw [v a (Finset.mem_insert_self _ _),mul_zero] at kill
    have eq : readRow φ (fun j => z ⬝ᵥ (p • P j - (A a ⬝ᵥ P j) • P k)) x =
        φ p * readRow φ (fun j => z ⬝ᵥ P j) x -
        φ (z ⬝ᵥ P k) * readRow φ (fun j => A a ⬝ᵥ P j) x := by
      simp only [dotProduct_sub,dotProduct_smul,smul_eq_mul]
      unfold readRow
      simp only [dotProduct]
      rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      simp only [Function.comp_apply,map_sub,map_mul]
      ring
    rw [eq,kill,mul_zero,sub_zero,f z,map_mul,mul_assoc]

/-- The determining-point hypothesis is used once, after the pivot
product is fixed. No nonvanishing at the Taylor centre is required. -/
theorem lift_kernel [Fintype α] [IsDomain K] (A : α → ι → R) (q : β → ι → R)
    (points : ∀ d : R, d ≠ 0 → ∃ (φ : R →+* K) (x : ι → K) (b : β),
      φ d ≠ 0 ∧ (∀ a, readRow φ (A a) x = 0) ∧ readRow φ (q b) x ≠ 0) :
    ∃ (y : ι → R) (b : β), (∀ a, A a ⬝ᵥ y = 0) ∧ q b ⬝ᵥ y ≠ 0 := by
  obtain ⟨d,P,hd,hp,f⟩ := eliminate (K:=K) A Finset.univ
  obtain ⟨φ,x,b,openPt,ker,hit⟩ := points d hd
  have e := f φ x (fun a _ => ker a) (q b)
  have someCol : ∃ j, q b ⬝ᵥ P j ≠ 0 := by
    by_contra! h
    apply mul_ne_zero openPt hit
    rw [← e]
    rw [show (fun j => q b ⬝ᵥ P j) = (0 : ι → R) from funext h]
    simp [readRow,dotProduct]
  obtain ⟨j,hj⟩ := someCol
  exact ⟨P j,b,fun a => hp a (Finset.mem_univ _) j,hj⟩

/-- A nonzero output survives a first finite jet, even if its
constant coefficient vanishes. -/
theorem first_jet [IsNoetherianRing R] (I : Ideal R) (proper : I ≠ ⊤)
    {z : R} (nz : z ≠ 0) :
    ∃ n : ℕ, z ∈ I ^ n ∧ z ∉ I ^ (n+1) := by
  classical
  have eventually : ∃ n : ℕ, z ∉ I ^ n := by
    by_contra! h
    have mem : z ∈ ⨅ n : ℕ, I ^ n := Ideal.mem_iInf.mpr h
    rw [I.iInf_pow_eq_bot_of_isDomain proper] at mem
    exact nz (by simpa using mem)
  have miss := Nat.find_spec eventually
  cases e : Nat.find eventually with
  | zero => simp [e] at miss
  | succ n =>
    exact ⟨n,not_not.mp (Nat.find_min eventually (by omega : n < Nat.find eventually)),e ▸ miss⟩

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar
