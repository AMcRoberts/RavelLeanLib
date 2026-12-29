import Foundations.NumberTheory.AbelianSurfaces.Scalar.SiegelJointSelection

/-! Ordered finite Hecke products and their compatible sheet histories.
Each stage can retain the existing section or apply the next operator.
Hecke equations are evaluated at the original level. The individual
translated terms are realized on a common refinement of that level. -/
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.MultiPrime
open Betti Places Foundations.Logic.Survival CategoryTheory Opposite
open scoped Classical
noncomputable section

abbrev GroupAt := FinitePart ℚ
abbrev Source := ↥(analyticSections principalFour)
abbrev Cosets (t : GroupAt) := Sheets principalFour t
local instance finiteCosets (t : GroupAt) : Fintype (Cosets t) :=
  @Fintype.ofFinite _ (four_sheets t)

variable (t : ℕ → GroupAt)

def Paths : ℕ → Type
  | 0 => Unit
  | n+1 => Option (Cosets (t n)) × Paths n

def Word : ℕ → Type
  | 0 => Unit
  | n+1 => Bool × Word n

instance words : ∀ n, Fintype (Word n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n+1 => let _ := words n
           inferInstanceAs (Fintype (Bool × Word n))

instance paths : ∀ n, Fintype (Paths t n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n+1 => let _ := paths n
           inferInstanceAs (Fintype (Option (Cosets (t n)) × Paths t n))

def skip : ∀ n, Paths t n
  | 0 => ()
  | n+1 => (none, skip n)

instance populated (n : ℕ) : Nonempty (Paths t n) := ⟨skip t n⟩

def forget (n : ℕ) (x : Paths t (n+1)) : Paths t n :=
  (show Option (Cosets (t n)) × Paths t n from x).2

def extendAt (n : ℕ) (x : Paths t n) : Paths t (n+1) := (none,x)

theorem onto (n : ℕ) : Function.Surjective (forget t n) :=
  fun x => ⟨extendAt t n x, rfl⟩

theorem path_survival :
    Nonempty (Thread (forget t)) ∧
    (∀ n, stableImage (forget t) n = Set.univ) ∧
    ∀ n (x : Paths t n), ∃ b : Thread (forget t), b.val n = x := by
  obtain ⟨⟨b,hb⟩,extend,_,_,_⟩ := finite_compatibilist_survival.{0,0} (forget t)
  have all (n : ℕ) (x : Paths t n) : x ∈ stableImage (forget t) n := by
    intro k
    induction k with
    | zero =>
      refine ⟨x,?_⟩
      change project (forget t) (le_refl n) x = x
      unfold project
      rw [show (homOfLE (le_refl n)).op = 𝟙 (op n) from Subsingleton.elim _ _,(diagram (forget t)).map_id]
      rfl
    | succ r ih =>
      obtain ⟨y,hy⟩ := ih
      obtain ⟨z,hz⟩ := onto t (n+r) y
      refine ⟨z,?_⟩
      rw [project_comp (forget t) (Nat.le_add_right n r) (Nat.le_succ (n+r)),
        project_next,hz,hy]
  exact ⟨⟨⟨b,hb⟩⟩,fun n => Set.eq_univ_of_forall (all n),fun n x => (extend n x).mpr (all n x)⟩

def chosen : ∀ n, Paths t n → Word n
  | 0, _ => ()
  | n+1, (a,x) => (a.isSome,chosen n x)

def move : ∀ n, Paths t n → GroupAt
  | 0, _ => 1
  | n+1, (none,x) => move n x
  | n+1, (some j,x) => ThetaTest.moves (t n) j * move n x

def evaluate : ∀ n, Word n → Source
  | 0, _ => thetaBase
  | n+1, (false,w) => evaluate n w
  | n+1, (true,w) => analyticHecke principalFour (t n) (evaluate n w)

abbrev level (n : ℕ) := translationLevel (move t n)

theorem step_sum (u : GroupAt) (f : Source) (g : Global ℚ) :
    adelic principalFour (analyticHecke principalFour u f).val g =
      ∑ j : Cosets u, adelic principalFour f.val (g * (1,ThetaTest.moves u j)) := by
  have full : Function.Bijective (fun j : Cosets u =>
      (QuotientGroup.mk (Quotient.out j) : Cosets u)) := by
    rw [show (fun j : Cosets u => (QuotientGroup.mk (Quotient.out j) : Cosets u)) = id from
      funext fun _ => Quotient.out_eq' _]
    exact Function.bijective_id
  change adelic principalFour (sectionHecke principalFour u f.val) g = _
  rw [section_translation principalFour u _ full, Finset.sum_apply]
  rfl

private theorem combine {G H : Type} [Group G] [Group H] (g : G × H) (x y : H) :
    g * (1,x*y) = g * (1,x) * (1,y) := by rw [mul_assoc]; simp

private theorem word_eq {n : ℕ} (a : Option (Cosets (t n))) (x : Paths t n)
    (i : Bool) (w : Word n) :
    chosen t (n+1) (a,x) = (i,w) ↔ a.isSome = i ∧ chosen t n x = w := by
  change (a.isSome,chosen t n x) = (i,w) ↔ _
  rw [Prod.mk.injEq]

/-- No independent choices of intermediate sections. Every summand retains
the complete ordered sequence of double-coset representatives. -/
theorem expansion (n : ℕ) (w : Word n) (g : Global ℚ) :
    adelic principalFour (evaluate t n w).val g =
      ∑ x : Paths t n, if chosen t n x = w then
        adelic principalFour thetaBase.val (g * (1,move t n x)) else 0 := by
  induction n generalizing g with
  | zero =>
    change Unit at w
    cases w
    let : Unique (Paths t 0) := inferInstanceAs (Unique Unit)
    rw [Fintype.sum_unique,if_pos (by rfl : chosen t 0 default = PUnit.unit)]
    change adelic principalFour thetaBase.val g = adelic principalFour thetaBase.val (g*1)
    rw [mul_one]
  | succ n ih =>
    change Bool × Word n at w
    obtain ⟨flag,w⟩ := w
    change _ = ∑ x : Option (Cosets (t n)) × Paths t n, _
    rw [Fintype.sum_prod_type,Fintype.sum_option]
    cases flag
    · simpa [word_eq,move,evaluate] using ih w g
    simp only [move,evaluate,Option.isSome_none,Option.isSome_some,
      word_eq,Bool.false_eq_true,false_and,if_false,true_and,
      Finset.sum_const_zero,zero_add]
    rw [step_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ih]
    simp only [combine]

theorem simultaneous (n : ℕ) :
    IsOpen (level t n : Set GroupAt) ∧ IsCompact (level t n : Set GroupAt) ∧
    (∀ u : GroupAt, Finite (Sheets (level t n) u)) ∧
    (∀ x : Paths t n, (∃ b : Thread (forget t), b.val n = x) ∧
      adelic (level t n) (thetaTranslate (move t n) x).val ≠ 0) ∧
    ∀ w : Word n, adelic principalFour (evaluate t n w).val =
      ∑ x : Paths t n, if chosen t n x = w then
        adelic (level t n) (thetaTranslate (move t n) x).val else 0 := by
  have op := translationLevel_open (move t n)
  have le : level t n ≤ principalFour := inf_le_left
  have comp := open_sub_integralLevel_compact ℚ
    (le.trans (congruenceLevel_le_integral ℚ fourSupport fourDepth)) op
  refine ⟨op,comp,fun u => sheets_finite _ u comp op,fun x =>
    ⟨(path_survival t).2.2 n x,thetaTranslate_nonzero _ x⟩,?_⟩
  intro w
  funext g
  rw [expansion,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro x _
  split
  · exact (congrFun (thetaTranslate_eval (move t n) x) g).symm
  rfl

#print axioms path_survival
#print axioms expansion
#print axioms simultaneous
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.MultiPrime
