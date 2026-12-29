import Foundations.NumberTheory.AbelianSurfaces.Scalar.MultiPrimeModeCount

/-! The distinguished mode on the actual span, at every coefficient
prime and every precision. All five conclusions of finite survival
apply to the same bonding map, including in the zero-mode case. -/
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.MultiPrime.Carrier
open Betti CategoryTheory AlgebraicGeometry
open Foundations.Logic.Survival
open scoped Classical CategoryTheory.MonObj
noncomputable section
attribute [local instance] primeFact finiteCosets finer
universe v
variable {A : Surface.Variety} [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
    {bad : Finset (Surface.Place ℚ)} (t : ℕ → GroupAt) (n : ℕ)
    {I : Type} [Fintype I] (B : I → Lift t n) (D : ℕ → Datum A bad)

theorem exact_image (m : ℕ) (z : Level t n B D m) :
    z ∈ stableImage (down t n B D) m ↔
    ∃ f ∈ Span t n B, f ≠ 0 ∧ joint D t n f ∧
      ∀ i : Fin m, eigen t n (D i.val) f (z.val i).val := by
  obtain ⟨full,_⟩ := complete_survival.{0,0} (down t n B D)
  rw [← full.extension]
  constructor
  · rintro ⟨b,rfl⟩
    obtain ⟨N,hN⟩ := kernel_cut t n B D
    obtain ⟨f,hf,nz,eq⟩ := (b.val N).property.1
    have hit : joint D t n f := by
      apply (hN f hf).mp
      intro i
      rw [← exact_value t n B D b N i]
      exact eq i
    refine ⟨f,hf,nz,hit,?_⟩
    intro i
    rw [exact_value]
    exact Subtype.ext (hit i.val)
  rintro ⟨f,hf,nz,hit,readings⟩
  let b : Thread (down t n B D) := ⟨pack t n B D f hf nz hit,fun _ => rfl⟩
  refine ⟨b,?_⟩
  apply Subtype.ext
  funext i
  exact Subtype.ext (identify t n (D i.val) f nz (Subtype.ext (hit i.val)) (readings i))

theorem present (a : Thread (cut D t)) :
    0 < Modes.multiplicity B (actionRow D t n a) ↔ Realized t n B D := by
  rw [Modes.positive]
  constructor
  · rintro ⟨f,hf,nz,h⟩
    have ne : f.val ≠ 0 := fun e => nz (Subtype.ext e)
    exact ⟨f,hf,fun e => ne (adelic_injective _ (e.trans (map_zero _).symm)),
      section_constituent _ _ ne,(joint_eq D t n a f).mp h⟩
  rintro ⟨f,hf,nz,_,hit⟩
  exact ⟨f,hf,fun e => nz (by rw [e,Submodule.coe_zero,map_zero]),(joint_eq D t n a f).mpr hit⟩

theorem complete_modes (a : Thread (cut D t)) :
    let d := down t n B D
    let R := actionRow D t n a
    let c := Modes.multiplicity B R
    CompleteSurvival.{0,v} d ∧
    Nonempty (Modes.Count B R) ∧
    (∃ M, ∀ m ≥ M, (Nonempty (Level t n B D m) ↔ 0 < c) ∧
      ∀ z : Level t n B D m, ∃! h : Thread d, h.val m = z) ∧
    (∀ k, Set.Subsingleton (stableImage d k)) ∧
    ((0 < c ∧ ∃! h : Thread d, ∃ f ∈ Span t n B,
      adelic (level t n) f.val ≠ 0 ∧ (∃ J, realizes (level t n) f.val J) ∧ joint D t n f ∧
      ∀ m (i : Fin m), eigen t n (D i.val) f (((h.val m).val i).val)) ∨
    (c = 0 ∧ (∃! m, FirstEmpty (Level t n B D) m) ∧ ∀ k, stableImage d k = ∅)) := by
  intro d R c
  obtain ⟨full,split⟩ := complete_survival.{0,v} d
  obtain ⟨M,control⟩ := stabilization t n B D
  have pos : 0 < c ↔ Realized t n B D := present t n B D a
  refine ⟨full,Modes.exact_counts B R,⟨M,fun m hm =>
    ⟨(control m hm).1.trans pos.symm,(control m hm).2⟩⟩,?_,?_⟩
  · intro k x hx y hy
    obtain ⟨b,rfl⟩ := (full.extension k x).mpr hx
    obtain ⟨e,rfl⟩ := (full.extension k y).mpr hy
    exact congrArg (fun h : Thread d => h.val k) (Subsingleton.elim b e)
  rcases split with live|none
  · have levels := full.existence.mp live
    refine Or.inl ⟨pos.mpr ((control M le_rfl).1.mp (levels M)),?_⟩
    rcases survival t n B D with done|⟨m,empty⟩
    · exact done
    exact ((levels m).elim empty.false).elim
  right
  refine ⟨Nat.eq_zero_of_not_pos ?_,none⟩
  intro h
  obtain ⟨m,first,_⟩ := none.1
  exact (((control (max M m) (le_max_left _ _)).1.mpr (pos.mp h)).elim
    (first.2 _ (le_max_right _ _)).false)

#print axioms exact_image
#print axioms present
#print axioms complete_modes
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.MultiPrime.Carrier
