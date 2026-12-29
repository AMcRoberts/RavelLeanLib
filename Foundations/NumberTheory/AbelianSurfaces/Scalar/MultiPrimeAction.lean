import Foundations.NumberTheory.AbelianSurfaces.Scalar.MultiPrimeFrames

/-! Test each tower at the common refined level of the entire product. -/
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.MultiPrime
open Betti Betti.ThetaTest Betti.SpinSheets ArithmeticDiagram CategoryTheory AlgebraicGeometry
open Foundations.Logic.Survival (Thread)
open scoped Classical CategoryTheory.MonObj
noncomputable section
attribute [local instance] primeFact finiteCosets

variable (t : ℕ → GroupAt)

def insert (k : ℕ) (a : Cosets (t k)) : ∀ j : ℕ, Paths t (k+1+j)
  | 0 => (some a,skip t k)
  | j+1 => (none,insert k a j)

theorem skip_one (n : ℕ) : move t n (skip t n) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem insert_move (k : ℕ) (a : Cosets (t k)) (j : ℕ) :
    move t (k+1+j) (insert t k a j) = moves (t k) a := by
  induction j with
  | zero =>
    change moves (t k) a * move t k (skip t k) = _
    rw [skip_one,mul_one]
  | succ j ih => exact ih

theorem level_le (k j : ℕ) : level t (k+1+j) ≤ translationLevel (moves (t k)) := by
  intro g hg
  obtain ⟨lev,all⟩ := (translationLevel_iff (move t (k+1+j)) g).mp hg
  refine (translationLevel_iff _ _).mpr ⟨lev,?_⟩
  intro a
  have step := all (insert t k a j)
  rw [insert_move] at step
  exact step

local instance finer (n : ℕ) (u : GroupAt) : Fintype (Sheets (level t n) u) :=
  @Fintype.ofFinite _ ((simultaneous t n).2.2.1 u)

theorem insert_eval (k : ℕ) (a : Cosets (t k)) (j : ℕ) :
    adelic (level t (k+1+j)) (thetaTranslate (move t (k+1+j)) (insert t k a j)).val =
      adelic (translationLevel (moves (t k))) (thetaTranslate (moves (t k)) a).val := by
  rw [thetaTranslate_eval,thetaTranslate_eval,insert_move]

variable {A : Surface.Variety} [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    {bad : Finset (Surface.Place ℚ)} (D : ℕ → Datum A bad)

def spinTowers (d k : ℕ) : GroupAt := tower (D k).place d

/-- The same three tests still detect the opposite translate after any
number of additional Hecke places. The sum uses the refined coset count. -/
theorem persistent_sheet (d : ℕ) (hd : 0 < d) (k : ℕ) (hp : 2 < prime (D k).place)
    (j : ℕ) :
    let u := spinTowers D d
    let n := k+1+j
    let L := level u n
    let x := insert u k (oppositeSheet (D k).place hp d) j
    (∃ b : Thread (cut D u), (b.val n).1 = x) ∧
    let f := (thetaTranslate (move u n) x).val
    adelic L f ≠ 0 ∧
    (∀ i, sectionHecke L (heckeElement ℚ (D i).p.val bad ((D i).place,0)) f =
      ({ D i with slot := 0 } : Datum A bad).target • f) ∧
    ∀ (m : Bool) (c : ℂ), ∃ l : Fin 3,
      adelic L (sectionHecke L (symbol (D k).place m) f) (sheetProbes (D k).place d m l) ≠
        c * adelic L f (sheetProbes (D k).place d m l) := by
  intro u n L
  let a := oppositeSheet (D k).place hp d
  let x := insert u k a j
  obtain ⟨b,hb⟩ := (joint_survival D u).2.2.1 n (record D u x)
  refine ⟨⟨b,congrArg Prod.fst hb⟩,?_⟩
  intro f
  refine ⟨thetaTranslate_nonzero _ _,?_,?_⟩
  · intro i
    exact SurfaceMatch.translated_central A (D i).basis bad (move u n) x (D i).place
  intro m c
  have pos : 0 < depth (D k).place.val d := hd.trans_le (Nat.le_add_left _ _)
  exact refined_three_point (D k).place hp d pos (level_le u k j) f (insert_eval u k a j) m c

#print axioms insert_move
#print axioms level_le
#print axioms insert_eval
#print axioms persistent_sheet
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.MultiPrime
