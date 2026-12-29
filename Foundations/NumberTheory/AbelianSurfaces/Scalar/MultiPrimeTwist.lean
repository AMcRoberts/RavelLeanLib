import Foundations.NumberTheory.AbelianSurfaces.Scalar.MultiPrimeCharacter

/-! The component character is among the comparisons in the scalar
surface theorem. At its distinguishing place the spin polynomial has
a nonzero odd part. -/
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.MultiPrime.Support
open Betti Surface Matrix CategoryTheory AlgebraicGeometry
open scoped Classical CategoryTheory.MonObj
noncomputable section

theorem neg_eval {K : Type} [Field K] (M : Four K) (z : K) :
    (-M).charpoly.eval z = M.charpoly.eval (-z) := by
  rw [Matrix.eval_charpoly,Matrix.eval_charpoly,map_neg,
    show -(Matrix.scalar Index z) - M = -(Matrix.scalar Index z - -M) by
      rw [sub_neg_eq_add,neg_add,sub_eq_add_neg],
    det_neg,show Fintype.card Index = 4 by simp [Index]]
  norm_num

variable {A : Surface.Variety} [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    {p : ℕ} [Fact p.Prime] (d : FirstLevel A p) (bad : Finset (Place ℚ))

def spinValue (v : Away ℚ p bad) :=
  readback bad (Radial.system (spinFactor A d.basis bad)) (v,1)

theorem even_if_zero (v : Away ℚ p bad) (h : commonSpin ℚ A d bad v.val)
    (zero : spinValue d bad v = 0) :
    let M := localMatrix A d.basis (placesFrob ℚ p bad) v
    M.charpoly = (-M).charpoly := by
  intro M
  obtain ⟨_,σ,_,_,_,compare⟩ := h
  obtain ⟨_,u,j,k,_,_,_,_,_,eq,poly,_⟩ := compare v rfl
  have cp : M.charpoly =
      (matrixAction d.basis (action A) σ ^ k * matrixAction d.basis (action A) (u⁻¹*j*u)).charpoly :=
    power_charpoly (matrixAction d.basis (action A)) _ _ _ _ _ eq
  let c := readings A d.basis (placesFrob ℚ p bad) (placesNorm ℚ p bad) (coefficientEmbedding p)
  have vanish : c (v,1) = 0 := by
    unfold spinValue at zero
    rw [readings_recovered] at zero
    exact zero
  let emb := coefficientEmbedding p
  have formula (z : ℂ) :
      fullSpin (placesNorm ℚ p bad v : ℂ) (c (v,0)) (c (v,1)) (c (v,2)) z =
      (M.charpoly.map emb).eval z := by
    rw [cp]
    exact poly z
  apply Polynomial.map_injective emb emb.injective
  apply Polynomial.funext
  intro z
  have neg : ((-M).charpoly.map emb).eval z = (M.charpoly.map emb).eval (-z) := by
    rw [← Matrix.charpoly_map,← Matrix.charpoly_map,Matrix.map_neg emb (map_neg emb),neg_eval]
  rw [neg,← formula,← formula,vanish]
  unfold fullSpin
  ring

/-- Removing the place over two only enlarges the finite excluded set
in the universal comparison. The final witness is outside the original
set and uses the original Frobenius and original basis. -/
theorem separating_place :
    ¬ allComparisons A d.basis ∨
    (∃ w, ¬ commonSpin ℚ A d bad w) ∨
    ∃ v : Away ℚ p bad, ChangesClass v ∧ spinValue d bad v ≠ 0 := by
  by_cases comp : allComparisons A d.basis
  · right
    by_cases spin : ∀ w, commonSpin ℚ A d bad w
    · right
      let enlarged := Insert.insert twoPlace bad
      have comparisons := comp ℚ enlarged ℚ_[p] (RingHom.id _) continuous_id
      obtain ⟨w,different⟩ := comparisons.2.1 (twist ℚ_[p]) (twist_continuous _)
        (twist_nontrivial _)
      have out : w.val ≠ twoPlace ∧ w.val ∉ bad := by
        simpa only [enlarged,Finset.mem_insert,not_or] using w.property.2
      let v : Away ℚ p bad := ⟨w.val,w.property.1,out.2⟩
      let M := localMatrix A d.basis (placesFrob ℚ p bad) v
      have changeBase :
          Spin.extend (baseAction ℚ A d.basis) (RingHom.id ℚ_[p]) (goodElement ℚ enlarged w) =
            M := by
        change M.map (RingHom.id ℚ_[p]) = M
        rfl
      rw [changeBase] at different
      rcases sign_at_place ℚ_[p] w out.1 with one|⟨neg,flip⟩
      · exact (different (by rw [one,one_smul])).elim
      refine ⟨v,flip,?_⟩
      intro zero
      apply different
      rw [neg,neg_one_smul]
      exact even_if_zero d bad v (spin v.val) zero
    exact Or.inl (not_forall.mp spin)
  exact Or.inl comp

#print axioms neg_eval
#print axioms even_if_zero
#print axioms separating_place
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.MultiPrime.Support
