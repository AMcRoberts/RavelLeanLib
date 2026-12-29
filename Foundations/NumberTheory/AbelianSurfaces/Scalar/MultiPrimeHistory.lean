import Foundations.NumberTheory.AbelianSurfaces.Scalar.MultiPrimeEigen

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.MultiPrime
open Betti Betti.ThetaTest Betti.SpinSheets ArithmeticDiagram CategoryTheory AlgebraicGeometry
open Foundations.Logic.Survival (Thread)
open scoped Classical CategoryTheory.MonObj
noncomputable section
attribute [local instance] primeFact finiteCosets finer

variable (t : ℕ → GroupAt)

def follow (a : ∀ k, Option (Cosets (t k))) : ∀ n, Paths t n
  | 0 => ()
  | n+1 => (a n,follow a n)

def isolated (k : ℕ) (a : Cosets (t k)) (i : ℕ) : Option (Cosets (t i)) :=
  if h : k = i then some (h ▸ a) else none

theorem inserted (k : ℕ) (a : Cosets (t k)) (j : ℕ) :
    follow t (isolated t k a) (k+1+j) = insert t k a j := by
  have before (i : ℕ) (hi : i ≤ k) : follow t (isolated t k a) i = skip t i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [follow,isolated,dif_neg (Nat.ne_of_gt hi),ih (Nat.le_of_succ_le hi)]
      rfl
  induction j with
  | zero =>
    change follow t (isolated t k a) (k+1) = _
    rw [follow,before k le_rfl,isolated,dif_pos rfl]
    rfl
  | succ j ih =>
    have less : k < k+1+j := Nat.lt_of_succ_le (Nat.le_add_right _ _)
    change follow t (isolated t k a) (k+1+j+1) = _
    rw [follow,isolated,dif_neg less.ne,ih]
    rfl

variable {A : Surface.Variety} [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]

def Permanent {bad : Finset (Surface.Place ℚ)} (D : ℕ → Datum A bad) (d k : ℕ) : Prop :=
    let u := spinTowers D (d+1)
    ∃ b : Thread (cut D u),
      (∀ n (i : Fin n), ((b.val n).2 i).val = PadicInt.toZModPow n (D i.val).value) ∧
      ∀ j, let n := k+1+j
        let L := level u n
        let f := (translated u n (b.val n).1).val
        adelic L f ≠ 0 ∧
        (∀ i, sectionHecke L (heckeElement ℚ (D i).p.val bad ((D i).place,0)) f =
          ({ D i with slot := 0 } : Datum A bad).target • f) ∧
        ∀ (m : Bool) (c : ℂ), ∃ l : Fin 3,
          adelic L (sectionHecke L (symbol (D k).place m) f) (sheetProbes (D k).place (d+1) m l) ≠
            c * adelic L f (sheetProbes (D k).place (d+1) m l)

theorem permanent_at {bad : Finset (Surface.Place ℚ)} (D : ℕ → Datum A bad) (d k : ℕ)
    (hp : 2 < prime (D k).place) : Permanent D d k := by
  unfold Permanent
  intro u
  let a := oppositeSheet (D k).place hp (d+1)
  let path := follow u (isolated u k a)
  let b : Thread (cut D u) :=
    ⟨fun n => record D u (path n),fun _ => Prod.ext rfl (Subsingleton.elim _ _)⟩
  refine ⟨b,(joint_survival D u).2.2.2 b,?_⟩
  intro j n L
  have same : (b.val n).1 = insert u k a j := inserted u k a j
  rw [same]
  exact (persistent_sheet D (d+1) (Nat.succ_pos d) k hp j).2

def number {bad : Finset (Surface.Place ℚ)} (z : Datum A bad) := prime z.place

theorem number_at {bad : Finset (Surface.Place ℚ)} (c : Chart A)
    (v : Surface.Away ℚ c.p.val bad) : number (c.atPlace v 1) = prime v := rfl

theorem unbounded_places (C : ℕ → Chart A) (bad : Finset (Surface.Place ℚ)) (i bound : ℕ) :
    ∃ k, 2 < number (schedule C bad k) ∧ bound < number (schedule C bad k) := by
  obtain ⟨v,odd,large⟩ := good_place (C i).p.val bad bound
  obtain ⟨k,hk⟩ := covers C i v 1
  refine ⟨k,?_⟩
  rw [hk,number_at]
  exact ⟨odd,large⟩

/-- One infinite history with every reading correct and both noncentral
equations failing on the same term at all subsequent product levels. -/
theorem simultaneous_history (seed : Chart A) (bad : Finset (Surface.Place ℚ))
    (bound d : ℕ) :
    let D := schedule (frames seed) bad
    ∃ k, bound < number (D k) ∧ Permanent D d k := by
  intro D
  obtain ⟨k,hp,large⟩ := unbounded_places (frames seed) bad 0 bound
  exact ⟨k,large,permanent_at D d k hp⟩

#print axioms unbounded_places
#print axioms permanent_at
#print axioms inserted
#print axioms simultaneous_history
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.MultiPrime
