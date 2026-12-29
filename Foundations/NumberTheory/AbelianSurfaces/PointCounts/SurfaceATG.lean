import Foundations.NumberTheory.AbelianSurfaces.PointCounts.SurfaceExactReadings
import Foundations.NumberTheory.AbelianSurfaces.ATG.Coherent
import Foundations.NumberTheory.AbelianSurfaces.Scalar.MultiPrimeSheets

/-! Simultaneous arithmetic on the original observer level, using a
single family of residue fibres for all coefficient characteristics. -/
namespace Foundations.NumberTheory.AbelianSurfaces.PointCounts
open Scalar Scalar.Betti Scalar.ArithmeticDiagram Scalar.MultiPrime ATG
open NumberField Foundations.Logic.Survival
open scoped Classical
noncomputable section

attribute [local instance] MultiPrime.finiteCosets Ideal.Quotient.field

abbrev Place := Surface.Place ℚ

/-- With 1 in the exclusion slot, every place outside bad is retained. -/
abbrev Site (bad : Finset Place) := Good 1 bad
abbrev Test (bad : Finset Place) := Label 1 bad

def site {bad : Finset Place} (v : Place) (h : v ∉ bad) : Site bad :=
  ⟨v,by rw [Nat.cast_one]; exact v.property.ne_top ∘ (Ideal.eq_top_iff_one _).mpr,h⟩

def fibre {A : Surface.Variety} (M : Model A) (v : Place) : Counts :=
  letI : v.val.IsMaximal := v.property
  counts M (𝓞 ℚ ⧸ v.val)

variable {A : Surface.Variety} (M : Model A) (bad : Finset Place)

def target (i : Test bad) : ℂ := (fibre M i.1.val).value i.2

theorem central_value (v : Site bad) :
    target M bad (v,0) = ((Surface.placesNorm ℚ 1 bad v : ℂ)^2)⁻¹ :=
  (fibre M v.val).central

theorem no_prime_excluded {p : ℕ} (v : Good p bad) (j : Fin 3) :
    heckeElement ℚ 1 bad (site v.val v.property.2,j) = heckeElement ℚ p bad (v,j) ∧
    target M bad (site v.val v.property.2,j) = (fibre M v.val).value j := ⟨rfl,rfl⟩

theorem central_data (K : Subgroup FiniteG) [∀ g, Fintype (Sheets K g)] :
    CentralData K (target M bad) := by
  intro v
  have := central_singleton K _ (central_commutes 1 bad v)
  let _ : Unique (Sheets K (heckeElement ℚ 1 bad (v,0))) :=
    { default := QuotientGroup.mk (1:K)
      uniq := fun _ => Subsingleton.elim _ _ }
  have card : sheetCount K (heckeElement ℚ 1 bad) (v,0) = 1 := Fintype.card_unique
  rw [central_value,countCharacter,card,Nat.cast_one,one_mul,scale_hecke]
  rfl

/-- All places in a finite observation use the same refinement index.
Their moduli can differ because the point counts enter the determinant. -/
abbrev Table (s : Finset (Site bad)) (n : ℕ) :=
  ∀ v : ↥s, (fibre M v.val.val).Level n

def down (s : Finset (Site bad)) (n : ℕ) (x : Table M bad s (n+1)) :
    Table M bad s n := fun v => (fibre M v.val.val).restrict n (x v)

def solution (s : Finset (Site bad)) (n : ℕ) : Table M bad s n :=
  fun v => (fibre M v.val.val).witness n

theorem table_survival (s : Finset (Site bad)) :
    CompleteSurvival.{0,0} (down M bad s) ∧
    (∃! _h : Thread (down M bad s), True) ∧
    ∀ n, stableImage (down M bad s) n = {solution M bad s n} := by
  obtain ⟨all,_⟩ := complete_survival.{0,0} (down M bad s)
  obtain ⟨a⟩ := all.existence.mpr (fun n => ⟨solution M bad s n⟩)
  have eq (h : Thread (down M bad s)) (n : ℕ) :
      h.val n = solution M bad s n := by
    rw [← h.property n]
    exact funext fun v => (fibre M v.val.val).one_step n _
  refine ⟨all,⟨a,trivial,fun h _ => Subtype.ext (funext fun n => (eq h n).trans (eq a n).symm)⟩,?_⟩
  intro n
  apply Set.ext
  intro x
  rw [← all.extension,Set.mem_singleton_iff]
  exact ⟨fun ⟨h,e⟩ => e.symm.trans (eq h n),fun e => ⟨a,(eq a n).trans e.symm⟩⟩

def Carries (s : Finset (Site bad)) (h : Thread (down M bad s)) (v : ↥s)
    (j : Fin 3) (z : ℤ) : Prop :=
  let C := fibre M v.val.val
  ∀ b : ℕ, ∀ hb : 0 < b,
    ZMod.castHom (C.covers_modulus b hb) (ZMod b) ((h.val b v).val j) = (z : ZMod b)

/-- The integral numerator is determined by the residues alone. -/
theorem lift_iff (s : Finset (Site bad)) (h : Thread (down M bad s)) (v : ↥s)
    (j : Fin 3) (z : ℤ) :
    Carries M bad s h v j z ↔ z = (fibre M v.val.val).numerators j := by
  let C := fibre M v.val.val
  let b : Thread C.restrict := ⟨fun n => h.val n v,fun n => congrFun (h.property n) v⟩
  refine ⟨fun hz => ?_,fun e => ?_⟩
  swap
  · rw [e]
    exact fun n hn => C.every_modulus n hn b j
  let a := z - C.numerators j
  have divides (n : ℕ) (hn : 0 < n) : (n : ℤ) ∣ a := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [show a = z - C.numerators j from rfl,Int.cast_sub,← hz n hn]
    exact sub_eq_zero.mpr (C.every_modulus n hn b j)
  apply sub_eq_zero.mp
  by_contra ne
  have le := Int.natAbs_le_of_dvd_ne_zero
    (divides (a.natAbs + 1) (Nat.succ_pos _)) (show a ≠ 0 from ne)
  rw [Int.natAbs_natCast] at le
  exact Nat.not_succ_le_self _ le

theorem table_reading (s : Finset (Site bad)) (h : Thread (down M bad s)) (v : ↥s)
    (j : Fin 3) :
    ∃! z : ℤ, Carries M bad s h v j z ∧
      (z : ℂ) / (fibre M v.val.val).scale = target M bad (v.val,j) :=
  ⟨_,⟨(lift_iff M bad s h v j _).mpr rfl,rfl⟩,fun _ hz => (lift_iff M bad s h v j _).mp hz.1⟩

variable (t : ℕ → GroupAt) (N : ℕ)

local instance sheets (u : GroupAt) : Fintype (Sheets (level t N) u) :=
  @Fintype.ofFinite _ ((simultaneous t N).2.2.1 u)

/-- Test a whole section against integers recovered from finite observations.
The right side of each Hecke equation uses only this table. -/
def TableMatch (s : Finset (Site bad)) (h : Thread (down M bad s))
    (f : sections (level t N)) : Prop :=
  ∀ v : ↥s, ∀ j : Fin 3, ∃ z : ℤ, Carries M bad s h v j z ∧
    sectionHecke (level t N) (heckeElement ℚ 1 bad (v.val,j)) f =
      ((z : ℂ) / (fibre M v.val.val).scale) • f

theorem tableMatch_iff (s : Finset (Site bad)) (h : Thread (down M bad s))
    (f : sections (level t N)) :
    TableMatch M bad t N s h f ↔
    ∀ v ∈ s, ∀ j, sectionHecke (level t N) (heckeElement ℚ 1 bad (v,j)) f =
      target M bad (v,j) • f := by
  constructor
  · intro ok v hv j
    obtain ⟨z,hz,e⟩ := ok ⟨v,hv⟩ j
    rw [(lift_iff M bad s h _ _ z).mp hz] at e
    exact e
  intro eq v j
  obtain ⟨z,⟨hz,value_eq⟩,_⟩ := table_reading M bad s h v j
  exact ⟨z,hz,by rw [value_eq]; exact eq v.val v.property j⟩

theorem observer_integral : level t N ≤ ATG.integralLevel := by
  have incl : level t N ≤ Places.integralLevel ℚ :=
    (show level t N ≤ principalFour from inf_le_left).trans
      (Places.congruenceLevel_le_integral ℚ fourSupport fourDepth)
  intro a ha
  have h := incl ha
  exact ⟨fun w i j => (local_integer w _).mpr (h.1 i j w),
    fun w i j => (local_integer w _).mpr (h.2.1 i j w)⟩

theorem reflection :
    ∃ (x y : ℝ) (f : sections (level t N)),
      let z := point (origin x y)
      let c := target M bad
      MarkedLaws (level t N) c (anyOrdering 1 bad) z f ∧
      value (level t N) bad f z 1 = c ∧
      (∀ i m, ∑ r, f.val z (path (level t N) (heckeElement ℚ 1 bad) i m r) = c i ^ m) ∧
      (∀ w, Follows (anyOrdering 1 bad) w →
        ∑ r, f.val z (endAt (level t N) w r) = (w.map c).prod) ∧
      (∀ w, OnePerPlace w → ∑ r, f.val z (endAt (level t N) w r) = (w.map c).prod) := by
  obtain ⟨x,y,xy⟩ := exists_pair
  let K := level t N
  let c := target M bad
  let o := anyOrdering 1 bad
  obtain ⟨f,mark⟩ := marked_laws K (simultaneous t N).2.1 (observer_integral t N)
    c (central_data M bad K) o xy
  let z := point (origin x y)
  exact ⟨x,y,f,mark,laws_readings K c o z f mark,power_rows K c o z f mark,
    follows_histories K c o z f mark,repeated_histories K c o z f mark⟩

#print axioms table_survival
#print axioms lift_iff
#print axioms table_reading
#print axioms tableMatch_iff
#print axioms central_value
#print axioms no_prime_excluded
#print axioms central_data
#print axioms observer_integral
#print axioms reflection
end
end Foundations.NumberTheory.AbelianSurfaces.PointCounts
