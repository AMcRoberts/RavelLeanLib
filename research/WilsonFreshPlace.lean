import research.WilsonRepeat

/-! An elementary supply of class-changing places for any coefficient
chart and any finite prefix. The place test needs no prescribed trace. -/
namespace Foundations.Logic.Survival.ExactWilson.Local.ReturnTest
open Foundations.NumberTheory.AbelianSurfaces.Scalar Betti MultiPrime SpinHistory
open MultiPrime.Support Betti.ThetaTest Betti.SpinSheets ArithmeticDiagram
open CategoryTheory AlgebraicGeometry
open scoped Classical CategoryTheory.MonObj
noncomputable section
attribute [local instance] MultiPrime.primeFact MultiPrime.finiteCosets MultiPrime.finer
open NumberField Surface

private theorem factor (N : ℕ) (res : (N : ZMod 4) = 3) :
    ∃ p : ℕ, p.Prime ∧ p ∣ N ∧ (p : ZMod 4) = 3 := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    have ne : N ≠ 1 := by
      intro e
      rw [e,Nat.cast_one] at res
      exact (by decide : (1 : ZMod 4) ≠ 3) res
    obtain ⟨p,pr,dv⟩ := Nat.exists_prime_and_dvd ne
    obtain ⟨m,h⟩ := dv
    have modEq : (p : ZMod 4) * (m : ZMod 4) = 3 := by rwa [← Nat.cast_mul,← h]
    have split : ∀ a b : ZMod 4, a*b = 3 → a = 3 ∨ b = 3 := by decide
    rcases split _ _ modEq with hp|hm
    · exact ⟨p,pr,⟨m,h⟩,hp⟩
    have nz : m ≠ 0 := by
      intro z
      rw [z,Nat.cast_zero] at hm
      exact (by decide : (0:ZMod 4) ≠ 3) hm
    have lt : m < N := h.symm ▸ lt_mul_of_one_lt_left (Nat.pos_of_ne_zero nz) pr.one_lt
    obtain ⟨q,hq,d,qm⟩ := ih m lt hm
    exact ⟨q,hq,d.trans (h.symm ▸ dvd_mul_left m p),qm⟩

theorem beyond (B : ℕ) : ∃ r : Nat.Primes, B < r.val ∧ (r.val : ZMod 4) = 3 := by
  let N := 4 * Nat.factorial B - 1
  have e : N + 1 = 4 * Nat.factorial B :=
    Nat.sub_add_cancel (Nat.mul_pos (by decide) (Nat.factorial_pos B))
  have res : (N : ZMod 4) = 3 := by
    have h := congrArg (fun a : ℕ => (a : ZMod 4)) e
    rw [Nat.cast_add,Nat.cast_one,Nat.cast_mul,show ((4:ℕ) : ZMod 4) = 0 by decide,zero_mul] at h
    exact (eq_sub_of_add_eq h).trans (by decide)
  obtain ⟨p,pr,dv,hp⟩ := factor N res
  refine ⟨⟨p,pr⟩,lt_of_not_ge ?_,hp⟩
  intro small
  have d : p ∣ N + 1 := by
    rw [e]
    exact dvd_mul_of_dvd_right (Nat.dvd_factorial pr.pos small) _
  exact pr.not_dvd_one ((Nat.dvd_add_iff_right dv).mpr d)

variable {A : Variety} [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]

theorem fresh_repeat (seed : Chart A) (bad : Finset (Place ℚ)) (n B : ℕ) :
    let S := schedule (frames seed) bad
    ∃ j l : ℕ, B < j ∧ j < l ∧ B < prime (S j).place ∧
      (S j).slot = 1 ∧ ChangesClass (S j).place ∧ Fresh S n (S j).place.val ∧
      (S l).op = (S j).op := by
  intro S
  let excluded := bad ∪ avoid S n
  let M := max (max B 2) (max seed.p.val (excluded.sup (cardinal ℚ)))
  obtain ⟨r,large,modEq⟩ := beyond M
  have card := overPrime_norm r
  have out : overPrime r ∉ excluded := by
    intro mem
    have small : cardinal ℚ (overPrime r) ≤ M :=
      (Finset.le_sup (f := cardinal ℚ) mem).trans ((le_max_right _ _).trans (le_max_right _ _))
    exact large.not_ge (card ▸ small)
  have away : (seed.p.val : 𝓞 ℚ) ∉ (overPrime r).val := by
    intro hit
    have d := (Central.member (loc (overPrime r)) (seed.p.val : ℤ)).mp
      (by rw [Int.cast_natCast]; exact hit)
    rw [← norm_eq_generator,card] at d
    have le := Nat.le_of_dvd seed.p.property.pos (Int.ofNat_dvd.mp d)
    exact large.not_ge (le.trans ((le_max_left _ _).trans (le_max_right _ _)))
  rw [Finset.mem_union,not_or] at out
  let v : Away ℚ seed.p.val bad := ⟨overPrime r,away,out.1⟩
  have gen : prime v = r.val := (norm_eq_generator v.val).symm.trans card
  have gt : B < prime v := by
    rw [gen]
    exact ((le_max_left _ _).trans (le_max_left _ _)).trans_lt large
  have flip : ChangesClass v := by
    refine ⟨?_,?_⟩
    · rw [gen]
      exact ((le_max_right _ _).trans (le_max_left _ _)).trans_lt large
    rintro ⟨z,hz⟩
    have h := congrArg (fun a : ℤ => (a : ZMod 4)) hz
    change (((cardinal ℚ (overPrime r) : ℤ) - 1 : ℤ) : ZMod 4) = ((4*z : ℤ) : ZMod 4) at h
    rw [card,Int.cast_sub,Int.cast_natCast,modEq,Int.cast_one,Int.cast_mul,
      show ((4:ℤ) : ZMod 4) = 0 by decide,zero_mul] at h
    exact (by decide : (3:ZMod 4) - 1 ≠ 0) h
  obtain ⟨j,hj,ej⟩ := repeats seed v B
  obtain ⟨l,hl,el⟩ := repeats seed v j
  have eq : S j = seed.atPlace v 1 := ej
  have same : S l = S j := el.trans ej.symm
  have data (a : Datum A bad) : a = seed.atPlace v 1 →
      B < prime a.place ∧ a.slot = 1 ∧ ChangesClass a.place ∧ Fresh S n a.place.val := by
    rintro rfl
    exact ⟨gt,rfl,flip,fresh_of_out S n _ out.2⟩
  obtain ⟨big,slot,fc,fresh⟩ := data _ eq
  exact ⟨j,l,hj,hl,big,slot,fc,fresh,congrArg Datum.op same⟩

#print axioms beyond
#print axioms fresh_repeat
end
end Foundations.Logic.Survival.ExactWilson.Local.ReturnTest
