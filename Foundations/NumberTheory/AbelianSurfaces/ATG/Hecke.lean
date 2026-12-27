import Foundations.NumberTheory.AbelianSurfaces.ATG.Central

/-! Exact ordered expansion of the project's finite Hecke sums.
A repeated group element still contributes once for each coset history.
The equations act on algebraic sections, with no regularity assumption. -/
namespace Foundations.NumberTheory.AbelianSurfaces.ATG
open Scalar Scalar.Betti Scalar.ArithmeticDiagram
open PisotSpec PisotSpec.IntrinsicTiling Matrix
noncomputable section
variable {F S : Type} [Field F] [NumberField F]

/-- A letter is the chosen sheet at the latest step. Each occurrence
emits all available indices in their representative order. -/
def fan (d : ℕ) : Subst d := ⟨fun _ => List.ofFn id⟩

def nextSlot {d : ℕ} (w : List (Fin d)) :
    (Fin w.length × Fin d) ≃ Slot (fan d) w where
  toFun p := ⟨p.1,Fin.cast (by simp [fan]) p.2⟩
  invFun s := (s.1,Fin.cast (by simp [fan]) s.2)
  left_inv p := by ext <;> rfl
  right_inv s := by rcases s with ⟨a,b⟩; rfl

/-- The integral address at the next depth. -/
def address {d : ℕ} (w : List (Fin d)) :
    (Fin w.length × Fin d) ≃ Fin (w.flatMap (fan d).img).length :=
  (nextSlot w).trans (Equiv.ofBijective _ (place_bijective (fan d) w))

theorem fan_width {d : ℕ} (a : Fin d) (m : ℕ) :
    width (fan d) m a = d^m := by
  induction m generalizing a with
  | zero => simp [width,Subst.iter]
  | succ m ih =>
    rw [width_succ]
    have eq : width (fan d) m = fun _ => d^m := funext ih
    rw [eq]
    simp [fan,pow_succ']

variable (K : Subgroup (FinitePart F)) (t : S → FinitePart F)
    [∀ i, Fintype (Sheets K (t i))] (i : S)

def start : Fin (sheetCount K t i) :=
  (Fintype.equivFin (Sheets K (t i))) (QuotientGroup.mk (1 : K))

def row (m : ℕ) : List (Fin (sheetCount K t i)) :=
  (fan (sheetCount K t i)).iter m (start K t i)

theorem row_length (m : ℕ) : (row K t i m).length = sheetCount K t i ^ m :=
  fan_width (start K t i) m

theorem indexed_rank (m : ℕ) :
    ((slotMatrix (fan (sheetCount K t i)) (row K t i m)).map
      (Int.castRingHom ℚ)).rank = sheetCount K t i ^ (m+1) := by
  rw [slot_rank _ _ (d := 0) (by simp) _ (by simp)]
  exact row_length K t i (m+1)

/-- Path products in the actual finite adelic group. -/
def move (j : Fin (sheetCount K t i)) : FinitePart F :=
  (sheetRep K t i j).val * t i

def path : (m : ℕ) → Fin (row K t i m).length → FinitePart F
  | 0, _ => 1
  | m+1, r =>
    let p := (address (row K t i m)).symm r
    path m p.1 * move K t i p.2

theorem path_at (m : ℕ) (a : Fin (row K t i m).length) (j : Fin (sheetCount K t i)) :
    path K t i (m+1) (address (row K t i m) (a,j)) =
      path K t i m a * move K t i j := by
  change path K t i m ((address (row K t i m)).symm (address (row K t i m) (a,j))).1 *
    move K t i ((address (row K t i m)).symm (address (row K t i m) (a,j))).2 = _
  rw [Equiv.symm_apply_apply]

theorem path_sum (m : ℕ) (f : FinitePart F → ℂ) :
    ∑ r, f (path K t i (m+1) r) =
      ∑ a, ∑ j, f (path K t i m a * move K t i j) := by
  have h := Equiv.sum_comp (address (row K t i m)) (fun r => f (path K t i (m+1) r))
  refine h.symm.trans ?_
  rw [Fintype.sum_prod_type]
  simp only [path_at]

theorem single_action (f : sections K) (z : FrameOrbit F) (b : FinitePart F) :
    (sectionHecke K (t i) f).val z b = ∑ j, f.val z (b * move K t i j) := by
  have h := sumAt_representatives K (t i) (sheetRep K t i) (sheet_full K t i)
    (f.val z) (f.property.2.1 z) b
  refine h.trans ?_
  simp only [move,mul_assoc]

theorem hecke_unfold (f : sections K) (z : FrameOrbit F) (b : FinitePart F) (m : ℕ) :
    ((sectionHecke K (t i) ^ m) f).val z b =
      ∑ r, f.val z (b * path K t i m r) := by
  induction m generalizing f with
  | zero =>
    have card := row_length K t i 0
    simp only [pow_zero, Module.End.one_apply,path,mul_one,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,card,one_smul]
  | succ m ih =>
    rw [pow_succ,Module.End.mul_apply,ih,path_sum K t i m (fun g => f.val z (b*g))]
    simp only [single_action K t i,mul_assoc]

theorem path_eq_iff (f : sections K) (c : ℂ) :
    (∀ z b, ∑ r, f.val z (b * path K t i 1 r) = c * f.val z b) ↔
      sectionHecke K (t i) f = c • f := by
  constructor
  · intro h
    apply Subtype.ext
    funext z b
    have e := hecke_unfold K t i f z b 1
    rw [pow_one] at e
    exact e.trans (h z b)
  · intro h z b
    rw [← hecke_unfold,pow_one,h]
    rfl


/-- The index incidence retains full rank at every depth. The signed
arithmetic value is the sum of the whole labelled row, at the same depth. -/
theorem powers (f : sections K) (c : ℂ) :
    sectionHecke K (t i) f = c • f ↔
    ∀ m : ℕ, ((slotMatrix (fan (sheetCount K t i)) (row K t i m)).map
        (Int.castRingHom ℚ)).rank = sheetCount K t i ^ (m+1) ∧
      ∀ z b, ∑ r, f.val z (b * path K t i m r) = c^m * f.val z b := by
  constructor
  · intro eigen m
    refine ⟨indexed_rank K t i m,fun z b => ?_⟩
    have iterate : (sectionHecke K (t i) ^ m) f = c^m • f := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ',Module.End.mul_apply,ih,map_smul,eigen,smul_smul,pow_succ]
    rw [← hecke_unfold,iterate]
    rfl
  · intro tests
    exact (path_eq_iff K t i f c).mp (fun z b => by simpa only [pow_one] using (tests 1).2 z b)
end
end Foundations.NumberTheory.AbelianSurfaces.ATG

