import research.LocalWilsonPopulation

/-! Exact restriction of a receiver's histories. Refinement forgets the
last insertion on the source record. Retaining a record at a finer
translation level leaves its entire adelic function unchanged. -/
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
    {F : Family 4} (O : Observer F) (s : F.ι) (k : ℕ) (y : Event 3)
open CategoryTheory Opposite
universe v
variable (t : ℕ → GroupAt) (n : ℕ) {I : Type} (X : I → Paths t n) (birth : I → ℕ)

def back (m : ℕ) (a : Active D O s k y t n birth (m+1)) :
    Active D O s k y t n birth m := by
  obtain ⟨⟨i,w⟩,seen⟩ := a
  change Option (Fibre D t n m) × Record D t n m at w
  obtain ⟨_|j,w⟩ := w
  · exact ⟨(i,w),seen⟩
  exact ⟨(i,w),seen.1⟩

def keep (m : ℕ) (a : Active D O s k y t n birth m) :
    Active D O s k y t n birth (m+1) :=
  ⟨(a.val.1,(none,a.val.2)),a.property⟩

theorem back_keep (m : ℕ) (a : Active D O s k y t n birth m) :
    back D O s k y t n birth m (keep D O s k y t n birth m a) = a := by
  rcases a with ⟨⟨i,w⟩,h⟩
  rfl

theorem keep_value (m : ℕ) (a : Active D O s k y t n birth m) :
    adelic (commonLevel D t n (m+1))
      (family D O s k y t n X birth (m+1) (keep D O s k y t n birth m a)).val =
    adelic (commonLevel D t n m) (family D O s k y t n X birth m a).val := by
  funext g
  rw [evaluation,evaluation]
  rfl

theorem histories [Fintype I] :
    let f := back D O s k y t n birth
    CompleteSurvival.{0,v} f ∧
      (Nonempty (Thread f) ↔ ∃ i, arrived O s k (birth i) y) ∧
      (∀ m, stableImage f m = Set.univ) ∧
      ∀ m (a : Active D O s k y t n birth m), ∃ b : Thread f, b.val m = a := by
  intro f
  have c := (complete_survival.{0,v} f).1
  have survives (m : ℕ) (a : Active D O s k y t n birth m) : a ∈ stableImage f m := by
    intro j
    induction j with
    | zero =>
      refine ⟨a,?_⟩
      change project f (le_refl m) a = a
      unfold project
      rw [show (homOfLE (le_refl m)).op = 𝟙 (op m) from Subsingleton.elim _ _,(diagram f).map_id]
      rfl
    | succ j ih =>
      obtain ⟨b,hb⟩ := ih
      refine ⟨keep D O s k y t n birth _ b,?_⟩
      rw [project_comp f (Nat.le_add_right m j) (Nat.le_succ (m+j)),project_next]
      change project f _ (back D O s k y t n birth _ (keep D O s k y t n birth _ b)) = a
      rw [back_keep,hb]
  refine ⟨c,?_,fun m => Set.eq_univ_of_forall (survives m),
    fun m a => (c.extension m a).mpr (survives m a)⟩
  rw [c.existence]
  exact ⟨fun h => (population_iff D O s k y t n birth 0).mp (h 0),
    fun h m => (population_iff D O s k y t n birth m).mpr h⟩

theorem later_visible {z : Event 3} (future : z-y ∈ forwardCone)
    (i m : ℕ) (w : Record D t n m) :
    visible D t n O s k y i m w → visible D t n O s k z i m w := by
  induction m with
  | zero =>
    rintro ⟨h,prior⟩
    exact ⟨h,by rw [← sub_add_sub_cancel z y]; exact LorentzChart.add_mem future prior⟩
  | succ m ih =>
    change Option (Fibre D t n m) × Record D t n m at w
    obtain ⟨_|j,w⟩ := w
    · exact ih w
    exact fun h => ⟨ih w h.1,heard_mono O s k (i+m) future h.2⟩

theorem earlier_span {z : Event 3} (future : z-y ∈ forwardCone) (m : ℕ) :
    SheetSelection.space (family D O s k y t n X birth m) ≤
    SheetSelection.space (family D O s k z t n X birth m) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a,rfl⟩
  let c : Active D O s k z t n birth m :=
    ⟨a.val,later_visible D O s k y t n future _ m a.val.2 a.property⟩
  exact Submodule.subset_span (Set.mem_range_self (f := family D O s k z t n X birth m) c)

#print axioms back_keep
#print axioms keep_value
#print axioms histories
#print axioms later_visible
#print axioms earlier_span

section CarrierMaps
variable {I₁ I₂ : Type} (U : I₁ → MultiPrime.Lift t n)
    (V : I₂ → MultiPrime.Lift t n) (add : SheetSelection.space U ≤ SheetSelection.space V)
include add

def retain (q : ℕ) (a : Carrier.Level t n U D q) : Carrier.Level t n V D q := by
  let value (j : Fin q) : Carrier.Label t n V (D j.val) :=
    ⟨(a.val j).val, by
      obtain ⟨f,hf,nz,e⟩ := (a.val j).property
      exact ⟨f,add hf,nz,e⟩⟩
  refine ⟨value,?_,a.property.2⟩
  obtain ⟨f,hf,nz,e⟩ := a.property.1
  exact ⟨f,add hf,nz,e⟩

theorem retain_down (q : ℕ) (a : Carrier.Level t n U D (q+1)) :
    Carrier.down t n V D q (retain D t n U V add (q+1) a) =
    retain D t n U V add q (Carrier.down t n U D q a) := by
  apply Subtype.ext
  funext j
  exact Subtype.ext rfl

theorem extend_thread (a : Thread (Carrier.down t n U D)) :
    ∃ b : Thread (Carrier.down t n V D),
      ∀ q (j : Fin q), ((b.val q).val j).val = ((a.val q).val j).val := by
  let b := fun q => retain D t n U V add q (a.val q)
  refine ⟨⟨b,?_⟩,fun _ _ => rfl⟩
  intro q
  exact (retain_down D t n U V add q _).trans (congrArg (retain D t n U V add q) (a.property q))

theorem keep_stable [Fintype I₁] [Fintype I₂] (q : ℕ) (a : Carrier.Level t n U D q)
    (live : a ∈ stableImage (Carrier.down t n U D) q) :
    retain D t n U V add q a ∈ stableImage (Carrier.down t n V D) q := by
  rw [Carrier.exact_image] at live ⊢
  obtain ⟨f,hf,nz,hit,labels⟩ := live
  exact ⟨f,add hf,nz,hit,labels⟩

end CarrierMaps

theorem keep_thread (m : ℕ) {z : Event 3} (future : z-y ∈ forwardCone)
    (a : Thread (Carrier.down (ordered D t n) (n+m) (family D O s k y t n X birth m) D)) :
    ∃ b : Thread (Carrier.down (ordered D t n) (n+m) (family D O s k z t n X birth m) D),
      ∀ q (j : Fin q), ((b.val q).val j).val = ((a.val q).val j).val :=
  extend_thread D _ _ _ _ (earlier_span D O s k y t n X birth future m) a

#print axioms retain_down
#print axioms keep_thread
#print axioms keep_stable
end
end Foundations.Logic.Survival.ExactWilson.Local
