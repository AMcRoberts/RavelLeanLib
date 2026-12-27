import Foundations.NumberTheory.AbelianSurfaces.ATG.Reflection
namespace Foundations.NumberTheory.AbelianSurfaces.ATG
open Scalar Scalar.Betti Scalar.ArithmeticDiagram Scalar.Cusp Matrix NumberField
open Classical
noncomputable section

open IsDedekindDomain HeightOneSpectrum
open scoped NumberField.AdeleRing RestrictedProduct

variable {B : Type} [Group B] (K : Subgroup B)

/-- Choose the transport of a single child once for the whole tree. -/
def turn (x : B) (k : K) := (step_transport K x k).choose

def carry (x : B) (k : K) (s : Sheets K x) :=
  ((step_transport K x k).choose_spec s).choose

theorem carry_eq (x : B) (k : K) (s : Sheets K x) :
    k.val * stepAt K x s = stepAt K x (turn K x k s) * (carry K x k s).val :=
  ((step_transport K x k).choose_spec s).choose_spec

def replay : (w : List B) → K → Equiv.Perm (History K w)
  | [], _ => Equiv.refl _
  | x :: w, k => follow (turn K x k) (fun s => replay w (carry K x k s))

def remainderAt : (w : List B) → K → History K w → K
  | [], k, _ => k
  | x :: w, k, i => remainderAt w (carry K x k i.1) i.2

theorem replay_value (w : List B) (k : K) (i : History K w) :
    k.val * endpoint K w i = endpoint K w (replay K w k i) * (remainderAt K w k i).val := by
  induction w generalizing k with
  | nil => simp [endpoint,remainderAt]
  | cons x w ih =>
    let r := carry K x k i.1
    change k.val * (stepAt K x i.1 * endpoint K w i.2) =
      (stepAt K x (turn K x k i.1) * endpoint K w (replay K w r i.2)) *
        (remainderAt K w r i.2).val
    rw [← mul_assoc,carry_eq,mul_assoc,ih,mul_assoc]

/-- The matching commutes with every cut. The next suffix starts at
the residual computed by the very same prefix. -/
theorem replay_cut (u v : List B) (k : K) (i : History K (u ++ v)) :
    let p := split K u v i
    split K u v (replay K (u ++ v) k i) =
      (replay K u k p.1, replay K v (remainderAt K u k p.1) p.2) ∧
    remainderAt K (u ++ v) k i = remainderAt K v (remainderAt K u k p.1) p.2 := by
  induction u generalizing k with
  | nil => exact ⟨rfl,rfl⟩
  | cons x u ih =>
    obtain ⟨e,h⟩ := ih (carry K x k i.1) i.2
    exact ⟨congrArg (fun q : History K u × History K v =>
      ((turn K x k i.1,q.1),q.2)) e,h⟩

/-- Both factors are actual histories. The product is the cut form of a
history of the concatenated word by cutEquiv and cut_endpoint. -/
abbrev CutHistory (x w : List B) := History K x × History K w

def restrictCut {x : List B} (u v : List B) (p : CutHistory K x (u ++ v)) : CutHistory K x u :=
  (p.1,(split K u v p.2).1)

def joined (x w : List B) (p : CutHistory K x w) :=
  endpoint K x p.1 * endpoint K w p.2

theorem join_exact (x w : List B) (i : History K (x ++ w)) :
    joined K x w (cutEquiv K x w i) = endpoint K (x ++ w) i :=
  (cut_endpoint K x w i).symm

theorem coherent_matching {x y : List B} (E : History K x ≃ History K y)
    (law : ∀ i, ∃ k : K, endpoint K x i = endpoint K y (E i) * k.val) :
    ∃ F : ∀ w, CutHistory K x w ≃ CutHistory K y w,
      (∀ w i, (F w i).1 = E i.1 ∧
        ∃ k : K, joined K x w i = joined K y w (F w i) * k.val) ∧
      ∀ u v i, restrictCut K u v (F (u ++ v) i) = F u (restrictCut K u v i) := by
  choose k hk using law
  let F := fun w => follow E (fun i => replay K w (k i))
  refine ⟨F,?_,?_⟩
  · intro w i
    refine ⟨rfl,remainderAt K w (k i.1) i.2,?_⟩
    change endpoint K x i.1 * endpoint K w i.2 =
      endpoint K y (E i.1) * endpoint K w (replay K w (k i.1) i.2) * _
    rw [hk,mul_assoc,replay_value,mul_assoc]
  · intro u v i
    exact congrArg (fun q : History K u × History K v => (E i.1,q.1))
      (replay_cut K u v (k i.1) i.2).1

/-- The same prefix matching works for every future population. The
individual matched histories agree under every right level invariant
reading, before taking sums and at every starting translate. -/
theorem coherent_recut {p : ℕ} {bad : Finset (Surface.Place ℚ)}
    (H : Subgroup FiniteG) (a b : List (Label p bad)) (eq : SameCuts a b) :
    let x := a.map (heckeElement ℚ p bad)
    let y := b.map (heckeElement ℚ p bad)
    ∃ (E : History H x ≃ History H y) (F : ∀ w, CutHistory H x w ≃ CutHistory H y w),
      (∀ i, ∃ k : H, endpoint H x i = endpoint H y (E i) * k.val) ∧
      (∀ w i, (F w i).1 = E i.1 ∧
        ∃ k : H, joined H x w i = joined H y w (F w i) * k.val) ∧
      (∀ u v i, restrictCut H u v (F (u ++ v) i) = F u (restrictCut H u v i)) ∧
      ∀ (f : sections H) z g w i,
        f.val z (g * joined H x w i) = f.val z (g * joined H y w (F w i)) := by
  intro x y
  obtain ⟨E,hE⟩ := recut H a b eq
  obtain ⟨F,hF,cuts⟩ := coherent_matching H E hE
  refine ⟨E,F,hE,hF,cuts,?_⟩
  intro f z g w i
  obtain ⟨k,hk⟩ := (hF w i).2
  rw [hk,← mul_assoc,f.property.2.1 z _ _ k.property]
end
end Foundations.NumberTheory.AbelianSurfaces.ATG

