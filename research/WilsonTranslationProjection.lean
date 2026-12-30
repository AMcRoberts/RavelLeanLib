import research.WilsonSignedCapacity

/-! The scalar section normalizes simultaneous translation of all insertion
sites. Each finite Wilson table pairs only with the translation average of
its test, even after an arbitrary pointwise operation on the complex moment. -/
namespace Foundations.Logic.Survival.ExactWilson.Modular.MarkedSection
open Foundations.Logic.Survival WilsonSlots
open Foundations.NumberTheory.AbelianSurfaces Scalar
open Foundations.Substitutions.WilsonTick CloverNative Bands Bands.Wordwise
open Filter Topology _root_.YangMills
open scoped Classical
noncomputable section

variable {X : Surface.Variety} {M : PointCounts.Model X} {bad : Finset PointCounts.Place}
  (D : MarkedSection M bad) {L : ℕ+} {d : ℕ}

/-- The scalar is the square of the lattice side length. -/
def translationWeight (L : ℕ+) (e : ℕ) := D.read (positionAt (L.val - 1) 2) e

theorem translation_unit (L : ℕ+) (e : ℕ) :
    D.translationWeight L e * (Fintype.card (Site L) : ℂ) = 1 := by
  have card : Fintype.card (Site L) = L.val^4 := by
    simp [Site,ZMod.card,show Fintype.card Axis = 4 by decide]
  rw [translationWeight,D.scalar_read,Nat.sub_add_cancel (show 1 ≤ L.val from L.property),
    card,Nat.cast_pow,inv_pow]
  exact inv_mul_cancel₀ (pow_ne_zero 4 (Nat.cast_ne_zero.mpr L.property.ne'))

private theorem average_const (L : ℕ+) (e : ℕ) (z : ℂ) :
    D.translationWeight L e * (∑ _ : Site L, z) = z := by
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc,D.translation_unit,one_mul]

def translationProjection (e : ℕ) (f : (Fin d → Site L) → ℂ) (y : Fin d → Site L) :=
  D.translationWeight L e * ∑ x : Site L, f (fun i => y i + x)

theorem projection_invariant (e : ℕ) (f : (Fin d → Site L) → ℂ)
    (y : Fin d → Site L) (x : Site L) :
    D.translationProjection e f (fun i => y i + x) = D.translationProjection e f y := by
  unfold translationProjection
  refine congrArg (_ * ·) (Fintype.sum_equiv (Equiv.addLeft x) _ _ fun z => ?_)
  exact congrArg f (funext fun i => add_assoc (y i) x z)

theorem projection_twice (e k : ℕ) (f : (Fin d → Site L) → ℂ) :
    D.translationProjection e (D.translationProjection k f) = D.translationProjection k f := by
  funext y
  change D.translationWeight L e *
    (∑ x : Site L, D.translationProjection k f (fun i => y i + x)) = _
  simp_rw [D.projection_invariant]
  exact D.average_const L e _

theorem projection_sum (e : ℕ) (f K : (Fin d → Site L) → ℂ)
    (fixed : ∀ (y : Fin d → Site L) (x : Site L), K (fun i => y i + x) = K y) :
    ∑ y, D.translationProjection e f y * K y = ∑ y, f y * K y := by
  have shift (x : Site L) : (∑ y : Fin d → Site L, f (fun i => y i + x) * K y) =
      ∑ y, f y * K y := by
    refine Fintype.sum_equiv (Equiv.addRight (fun _ : Fin d => x)) _ _ fun y => ?_
    exact congrArg (f (fun i => y i + x) * ·) (fixed y x).symm
  simp only [translationProjection,mul_assoc,Finset.sum_mul]
  rw [← Finset.mul_sum,Finset.sum_comm]
  simp_rw [shift]
  exact D.average_const L e _

variable {g : GaugeGroup} {s : ℝ} (b : Thread (Fine.forgetGrid g s))

/-- The test on tuples is free to depend on the mesh and volume. -/
def testRead (N p extra : ℕ) (v : Fin d → Token) (f : Sites g s N p d → ℂ) (Φ : ℂ → ℂ) :=
  D.weight N d extra * ∑ y, f y * Φ (Fine.entry g s (b.val (gridIndex (d,N,p) + extra))
    (d,N,p) (Nat.le_add_right _ extra) v y)

theorem testRead_projection (hs : 0 < s) (N p extra e : ℕ) (v : Fin d → Token)
    (f : Sites g s N p d → ℂ) (Φ : ℂ → ℂ) :
    D.testRead b N p extra v (D.translationProjection e f) Φ =
      D.testRead b N p extra v f Φ := by
  unfold testRead
  rw [Fine.entry_exact g s hs]
  refine congrArg (_ * ·) (D.projection_sum e f _ fun y x => ?_)
  exact congrArg Φ (moment_translate hs N p v y x)

theorem projected_full (hs : 0 < s) (N p extra e : ℕ) (v : Fin d → Token)
    (t : WilsonFamily.SeparatedTest d) :
    D.testRead b N p extra v
      (D.translationProjection e (fun y => t (locate (family g s) N p y))) id =
      Fine.tableSmear g s b N p v t extra := by
  rw [D.testRead_projection b hs]
  exact D.smear_exact b N p v t extra

theorem projected_clip (hs : 0 < s) (N p extra e r : ℕ) (a : Letters d) (t : Probe d) :
    D.testRead b N p extra (basis ∘ a)
      (D.translationProjection e (fun y => t (locate (family g s) N p y)))
      (fun z => if ‖z‖ ≤ r then z else 0) =
      tableClipProbe g s b a r N p t extra := by
  rw [D.testRead_projection b hs,testRead,D.mesh_weight g s]
  rfl

theorem projected_tail (hs : 0 < s) (N p extra e r : ℕ) (a : Letters d)
    (t : WilsonFamily.SeparatedTest d) :
    D.testRead b N p extra (basis ∘ a)
      (D.translationProjection e (fun y => t (locate (family g s) N p y)))
      (fun z => z - if ‖z‖ ≤ r then z else 0) =
      tableTail g s b a r N p t extra := by
  rw [tableTail,tableClipSmear,← D.projected_full b hs N p extra e,
    ← D.projected_clip b hs N p extra e]
  unfold testRead
  rw [← mul_sub,← Finset.sum_sub_distrib]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun _ _ => ?_)
  exact mul_sub _ _ _


/-- The identity holds pointwise for arbitrary probes and nonlinear
cutoffs. No common upper bound for the sizes of the grids is used. -/
def TranslationRead : Prop :=
  ∀ N p extra e d, ∀ v : Fin d → Token, ∀ f : Sites g s N p d → ℂ, ∀ Φ : ℂ → ℂ,
    D.testRead b N p extra v (D.translationProjection e f) Φ =
      D.testRead b N p extra v f Φ ∧
    D.testRead b N p extra v (f - D.translationProjection e f) Φ = 0

theorem translation_read (hs : 0 < s) : D.TranslationRead b := by
  intro N p extra e d v f Φ
  have eq := D.testRead_projection b hs N p extra e v f Φ
  refine ⟨eq,?_⟩
  simp only [testRead,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib,mul_sub] at eq ⊢
  exact sub_eq_zero.mpr eq.symm

/-- The complementary probe cancels on the original table at every stage.
The cutoff, arity, word, mesh, volume and both recovery depths may all change. -/
theorem changing_complement (hs : 0 < s) (m o n extra e : ℕ → ℕ)
    (v : ∀ j, Fin (n j) → Token) (f : ∀ j, Sites g s (m j) (o j) (n j) → ℂ)
    (Φ : ℕ → ℂ → ℂ) :
    Tendsto (fun j => D.testRead b (m j) (o j) (extra j) (v j)
      (f j - D.translationProjection (e j) (f j)) (Φ j)) atTop (𝓝 0) := by
  exact tendsto_const_nhds.congr fun j =>
    (D.translation_read b hs (m j) (o j) (extra j) (e j) (n j) (v j) (f j) (Φ j)).2.symm

end
end Foundations.Logic.Survival.ExactWilson.Modular.MarkedSection

#print axioms Foundations.Logic.Survival.ExactWilson.Modular.MarkedSection.projection_twice
#print axioms Foundations.Logic.Survival.ExactWilson.Modular.MarkedSection.projected_full
#print axioms Foundations.Logic.Survival.ExactWilson.Modular.MarkedSection.projected_clip
#print axioms Foundations.Logic.Survival.ExactWilson.Modular.MarkedSection.projected_tail
#print axioms Foundations.Logic.Survival.ExactWilson.Modular.MarkedSection.changing_complement
