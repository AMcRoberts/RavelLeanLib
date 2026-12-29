import research.SpinHistoryComparison
import research.LocalWilsonGeometry

/-! The Wilson input is a birth and its ordered response offset. Its
incoming and consumed readings are taken on one decoded receiver path.
A local interaction carries every term of the original Hecke sum. -/
namespace Foundations.Logic.Survival.ExactWilson.Local
open Foundations.NumberTheory.AbelianSurfaces.Scalar Betti MultiPrime
open MultiPrime.Support SpinHistory
open Foundations.Substitutions.Evolution LorentzChart HistorySupport
open Foundations.Substitutions.WilsonTick CloverNative CloverNative.Assembly Waiting Horizon
open PisotSpec.AdelicSadic AlgebraicGeometry CategoryTheory
open scoped Classical CategoryTheory.MonObj
noncomputable section
attribute [local instance] MultiPrime.primeFact MultiPrime.finiteCosets MultiPrime.finer

variable {A : Surface.Variety} [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    {bad : Finset (Surface.Place ℚ)} (D : ℕ → Datum A bad)
    (t : ℕ → GroupAt) (n : ℕ)

abbrev Fibre (j : ℕ) := Sheets (level t n) (D j).op
def step (j : ℕ) (a : Fibre D t n j) : GroupAt := (Quotient.out a).val * (D j).op

def Record : ℕ → Type
  | 0 => Unit
  | j+1 => Option (Fibre D t n j) × Record j

instance records : ∀ m, Fintype (Record D t n m)
  | 0 => inferInstanceAs (Fintype Unit)
  | j+1 => let _ := records j
           inferInstanceAs (Fintype (Option (Fibre D t n j) × Record D t n j))

def idle : ∀ m, Record D t n m
  | 0 => ()
  | j+1 => (none,idle j)

def advance : ∀ m, Record D t n m → GroupAt
  | 0, _ => 1
  | j+1, (none,w) => advance j w
  | j+1, (some a,w) => step D t n j a * advance j w

theorem idle_move (m : ℕ) : advance D t n m (idle D t n m) = 1 := by
  induction m with
  | zero => rfl
  | succ m ih => exact ih

variable {F : Family 4} (O : Observer F) (s : F.ι) (k : ℕ) (y : Event 3)

def visible (start : ℕ) : ∀ m, Record D t n m → Prop
  | 0, _ => arrived O s k start y
  | j+1, (none,w) => visible start j w
  | j+1, (some _,w) => visible start j w ∧ heard O s k (start+j) y

theorem idle_iff (start m : ℕ) :
    visible D t n O s k y start m (idle D t n m) ↔ arrived O s k start y := by
  induction m with
  | zero => rfl
  | succ m ih => exact ih

theorem requires_arrival (start m : ℕ) (w : Record D t n m) :
    visible D t n O s k y start m w → arrived O s k start y := by
  induction m with
  | zero => exact fun h => h
  | succ j ih =>
    change Option (Fibre D t n j) × Record D t n j at w
    obtain ⟨_|a,w⟩ := w
    · exact ih w
    exact fun h => ih w h.1

/-- Keep the first n Wilson steps, then perform the scheduled
correspondences in their given order. This sequence does not depend on
the local observation horizon or on an enumeration of sections. -/
def ordered (j : ℕ) : GroupAt := if j < n then t j else (D (j-n)).op

theorem next (j : ℕ) : ordered D t n (n+j) = (D j).op := by
  rw [ordered,if_neg (Nat.not_lt.mpr (Nat.le_add_right _ _)),Nat.add_sub_cancel_left]

private theorem prefix_word (u : ℕ → GroupAt) (same : ∀ j < n, u j = t j)
    (x : Paths t n) (a : principalFour) :
    ∃ p : Paths u n, ∃ b : principalFour, a.val * move t n x = move u n p * b.val := by
  induction n generalizing a with
  | zero =>
    refine ⟨(),a,?_⟩
    change a.val * 1 = 1 * a.val
    rw [mul_one,one_mul]
  | succ j ih =>
    have eq := fun i hi => same i (Nat.lt_succ_of_lt hi)
    change Option (Cosets (t j)) × Paths t j at x
    obtain ⟨_|c,w⟩ := x
    · obtain ⟨p,b,h⟩ := ih eq w a
      exact ⟨(none,p),b,h⟩
    let r := a * Quotient.out c
    obtain ⟨v,hv⟩ := ThetaTest.sheet_factor (u j) r
    obtain ⟨p,b,h⟩ := ih eq w v
    refine ⟨(some (QuotientGroup.mk r),p),b,?_⟩
    change a.val * ((↑(Quotient.out c) * t j) * move t j w) =
      (ThetaTest.moves (u j) (QuotientGroup.mk r) * move u j p) * b.val
    have factor : r.val * t j = ThetaTest.moves (u j) (QuotientGroup.mk r) * v.val :=
      (congrArg (r.val * ·) (same j (Nat.lt_succ_self _)).symm).trans hv
    rw [← mul_assoc,← mul_assoc]
    change (r.val * t j) * move t j w = _
    rw [factor,mul_assoc,h,mul_assoc]

/-- Absorb the change of coset representative into the preceding
factor of this very word, stopping at a right level-four stabilizer. -/
theorem ordered_word (x : Paths t n) (m : ℕ) (w : Record D t n m) (a : principalFour) :
    ∃ p : Paths (ordered D t n) (n+m), ∃ b : principalFour,
      a.val * (advance D t n m w * move t n x) =
        move (ordered D t n) (n+m) p * b.val := by
  let u := ordered D t n
  induction m generalizing a with
  | zero =>
    change ∃ p : Paths u n, ∃ b : principalFour,
      a.val * (1 * move t n x) = move u n p * b.val
    rw [one_mul]
    exact prefix_word t n u (fun j hj => if_pos hj) x a
  | succ j ih =>
    change Option (Fibre D t n j) × Record D t n j at w
    obtain ⟨_|c,w⟩ := w
    · obtain ⟨p,b,h⟩ := ih w a
      exact ⟨(none,p),b,h⟩
    have sub : level t n ≤ principalFour := inf_le_left
    let r : principalFour := a * ⟨(Quotient.out c).val,sub (Quotient.out c).property⟩
    obtain ⟨v,hv⟩ := ThetaTest.sheet_factor (u (n+j)) r
    obtain ⟨p,b,h⟩ := ih w v
    refine ⟨(some (QuotientGroup.mk r),p),b,?_⟩
    change a.val * ((((Quotient.out c).val * (D j).op) * advance D t n j w) * move t n x) =
      (ThetaTest.moves (u (n+j)) (QuotientGroup.mk r) * move u (n+j) p) * b.val
    have factor : r.val * (D j).op =
        ThetaTest.moves (u (n+j)) (QuotientGroup.mk r) * v.val :=
      (congrArg (r.val * ·) (next D t n j).symm).trans hv
    rw [mul_assoc ((Quotient.out c).val * _) (advance D t n j w),← mul_assoc a.val,
      ← mul_assoc a.val (Quotient.out c).val]
    change (r.val * (D j).op) * (advance D t n j w * move t n x) = _
    rw [factor,mul_assoc,h,mul_assoc]

theorem refine_level (m : ℕ) : level (ordered D t n) (n+m+1) ≤ level (ordered D t n) (n+m) := by
  intro g hg
  obtain ⟨base,h⟩ := (translationLevel_iff _ _).mp hg
  exact (translationLevel_iff _ _).mpr ⟨base,fun x => h (none,x)⟩

#print axioms ordered_word
#print axioms refine_level
#print axioms idle_iff
#print axioms requires_arrival
end
end Foundations.Logic.Survival.ExactWilson.Local
