import Foundations.NumberTheory.AbelianSurfaces.Scalar.MultiPrimeTwist

/-! A single finite residue detects loss at every depth of a population
supported on one multiplier class. The test position and precision are
fixed before choosing the population and its common translation level. -/
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.MultiPrime.Support
open Betti Surface CategoryTheory AlgebraicGeometry SheetSelection
open scoped Classical CategoryTheory.MonObj
noncomputable section
attribute [local instance] primeFact finer

variable {A : Variety} [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    {p : ℕ} [Fact p.Prime] (d : FirstLevel A p) (bad : Finset (Place ℚ))

def detects (a : Datum A bad) : Prop :=
  a.slot = 1 ∧ ChangesClass a.place ∧ a.target ≠ 0

theorem scheduled (seed : Chart A) (v : Away ℚ p bad)
    (flip : ChangesClass v) (nz : spinValue d bad v ≠ 0) :
    ∃ k, detects bad (schedule (frames seed) bad k) := by
  let r : Nat.Primes := ⟨p,Fact.out⟩
  have fr : Nonempty (Frame A r) := ⟨d.basis⟩
  have e : frames seed p = ⟨r,Classical.choice fr⟩ := by
    rw [frames,dif_pos (show Nat.Prime p from Fact.out)]
    change atPrime seed r = _
    rw [atPrime,dif_pos fr]
  have find (c : Chart A) : c = frames seed p →
      ∀ w : Away ℚ c.p.val bad, ∃ k, schedule (frames seed) bad k = c.atPlace w 1 := by
    rintro rfl w
    exact covers (frames seed) p w 1
  let c : Chart A := ⟨r,Classical.choice fr⟩
  obtain ⟨k,hit⟩ := find c e.symm v
  refine ⟨k,?_⟩
  rw [hit]
  refine ⟨rfl,flip,?_⟩
  rw [Datum.readback]
  unfold spinValue at nz
  rw [(frame_independent bad r d.basis (Classical.choice fr)).2.2] at nz
  exact nz

theorem finite_place (seed : Chart A) :
    ¬ allComparisons A d.basis ∨ (∃ v, ¬ commonSpin ℚ A d bad v) ∨
    let D := schedule (frames seed) bad
    ∃ k h : ℕ, detects bad (D k) ∧ PadicInt.toZModPow h (D k).value ≠ 0 := by
  rcases separating_place d bad with no|no|⟨v,flip,nz⟩
  · exact Or.inl no
  · exact Or.inr (Or.inl no)
  obtain ⟨k,hit⟩ := scheduled d bad seed v flip nz
  right
  right
  intro D
  have ne : (D k).value ≠ 0 := by
    intro eq
    apply hit.2.2
    change Surface.complexRead (D k).p.val (D k).value = 0
    rw [eq,map_zero]
  have someDigit := not_forall.mp (mt PadicInt.ext_of_toZModPow.mp ne)
  obtain ⟨h,hh⟩ := someDigit
  rw [map_zero] at hh
  exact ⟨k,h,hit,hh⟩

theorem empty_after (D : ℕ → Datum A bad) (k h : ℕ)
    (test : detects bad (D k)) (digit : PadicInt.toZModPow h (D k).value ≠ 0)
    (t : ℕ → GroupAt) (n : ℕ) {I : Type} (x : I → Paths t n) (u : Component)
    (word : ∀ i, component (move t n (x i)) = u)
    (m : ℕ) (hm : max (k+1) h ≤ m) :
    IsEmpty (Carrier.Level t n (translated t n ∘ x) D m) := by
  constructor
  intro z
  let j : Fin m := ⟨k,(max_le_iff.mp hm).1⟩
  obtain ⟨f,hf,nz,eq⟩ := z.property.1
  let y := (z.val j).val
  let c := complexRead (D k).p.val y
  have op : (D k).op = ThetaTest.symbol (D k).place false := by
    unfold Datum.op
    rw [test.1]
    rfl
  have eig : sectionHecke (level t n) (D k).op f.val = c • f.val := congrArg Subtype.val (eq j)
  rw [op] at eig
  have zero : c = 0 := scalar_zero (D k).place t n x u test.2.1 word f hf nz c eig
  have integralZero : y = 0 :=
    IsFractionRing.injective ℤ_[(D k).p.val] ℚ_[(D k).p.val]
      ((coefficientEmbedding (D k).p.val).injective (zero.trans (map_zero _).symm) |>.trans
        (map_zero _).symm)
  have e : PadicInt.toZModPow m y = PadicInt.toZModPow m (D k).value := z.property.2 j
  rw [integralZero,map_zero] at e
  apply digit
  rw [← PadicInt.cast_toZModPow h m (max_le_iff.mp hm).2 (D k).value,← e]
  simp

#print axioms scheduled
#print axioms finite_place
#print axioms empty_after
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.MultiPrime.Support
