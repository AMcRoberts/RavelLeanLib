import Foundations.NumberTheory.AbelianSurfaces.PointCounts.MarkedSection
import Foundations.NumberTheory.AbelianSurfaces.PointCounts.ContinuousMark
import Foundations.NumberTheory.AbelianSurfaces.Scalar.MultiPrimeSheets

/-! One analytic section, all word lengths, all indexed sheets on the
common level. The incoming section ranges over the entire normalized fibre. -/
namespace Foundations.NumberTheory.AbelianSurfaces.PointCounts.ContinuousMark
open Scalar Scalar.Betti Scalar.Discrete Scalar.ArithmeticDiagram Scalar.MultiPrime
open Foundations.Logic.Survival NumberField Filter Topology
open scoped Classical Matrix.Norms.Elementwise
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
local notation "K" => principalFour
attribute [local instance] MultiPrime.finiteCosets PointCounts.sheets

variable (f : Space) (t : ℕ → GroupAt)

def sheet (n : ℕ) (j : Paths t n) : analyticSections (level t n) := by
  let a := move t n
  refine ⟨⟨fun x b => f.val.val x (b * a j),?_,?_,?_⟩,fun b => f.property (b * a j)⟩
  · intro γ u b
    dsimp only
    rw [mul_assoc (finiteMap ℚ γ)]
    exact f.val.property.1 γ u (b*a j)
  · intro x b k hk
    have h := f.val.property.2.1 x (b*a j) _ (((translationLevel_iff a k).mp hk).2 j)
    simpa only [mul_assoc,mul_inv_cancel_left] using h
  · intro x y D m eq weight b
    exact f.val.property.2.2 x y D m eq weight (b*a j)

theorem sheet_read (n : ℕ) (j : Paths t n) (g : Global ℚ) :
    adelic (level t n) (sheet f t n j).val g =
      adelic K f.val (g * (1,move t n j)) := by
  change f.val.val (point g.1) (g.2 * move t n j) =
    f.val.val (point (g.1 * 1)) (g.2 * move t n j)
  rw [mul_one]

def act : ∀ n, Word n → Space
  | 0, _ => f
  | n+1, (false,w) => act n w
  | n+1, (true,w) => analyticHecke K (t n) (act n w)

private theorem combine {G H : Type} [Group G] [Group H] (g : G × H) (x y : H) :
    g * (1,x*y) = g * (1,x) * (1,y) := by rw [mul_assoc]; simp

private theorem word_eq {n : ℕ} (a : Option (Cosets (t n))) (x : Paths t n)
    (i : Bool) (w : Word n) :
    chosen t (n+1) (a,x) = (i,w) ↔ a.isSome = i ∧ chosen t n x = w := by
  change (a.isSome,chosen t n x) = (i,w) ↔ _
  rw [Prod.mk.injEq]

/-- No independent choices of intermediate sections. Every summand retains
the complete ordered sequence of double-coset representatives. -/
theorem word_read (n : ℕ) (w : Word n) (g : Global ℚ) :
    adelic principalFour (act f t n w).val g =
      ∑ x : Paths t n, if chosen t n x = w then
        adelic principalFour f.val (g * (1,move t n x)) else 0 := by
  induction n generalizing g with
  | zero =>
    change Unit at w
    cases w
    let : Unique (Paths t 0) := inferInstanceAs (Unique Unit)
    rw [Fintype.sum_unique,if_pos (by rfl : chosen t 0 default = PUnit.unit)]
    change adelic principalFour f.val g = adelic principalFour f.val (g*1)
    rw [mul_one]
  | succ n ih =>
    change Bool × Word n at w
    obtain ⟨flag,w⟩ := w
    change _ = ∑ x : Option (Cosets (t n)) × Paths t n, _
    rw [Fintype.sum_prod_type,Fintype.sum_option]
    cases flag
    · simpa [word_eq,move,act] using ih w g
    simp only [move,act,Option.isSome_none,Option.isSome_some,
      word_eq,Bool.false_eq_true,false_and,if_false,true_and,
      Finset.sum_const_zero,zero_add]
    rw [step_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ih]
    simp only [combine]

/-- All the marked terms and all their finite sums can be read on one
neighbourhood of the frame, with the original similitude restored. -/
theorem common_chart (n : ℕ) (b : GroupAt) (x : FrameOrbit ℚ) :
    ∃ G : Paths t n → (InfinitePlace ℚ → Frame) → ℂ,
      (∀ j, AnalyticAt ℂ (G j) x.val.1) ∧
      (∀ w : Word n, AnalyticAt ℂ (fun P =>
        ∑ j : Paths t n, if chosen t n j = w then G j P else 0) x.val.1) ∧
      ∀ᶠ P in 𝓝 x.val.1, ∀ y : FrameOrbit ℚ, y.val.1 = P →
        (∀ j, (sheet f t n j).val.val y b = y.val.2^3 * G j P) ∧
        ∀ w : Word n, (act f t n w).val.val y b =
          y.val.2^3 * ∑ j : Paths t n, if chosen t n j = w then G j P else 0 := by
  choose G analytic localEq using fun j : Paths t n => (sheet f t n j).property b x
  refine ⟨G,analytic,fun w => ?_,?_⟩
  · apply Finset.analyticAt_fun_sum
    intro j _
    by_cases hit : chosen t n j = w
    · simp only [if_pos hit]
      exact analytic j
    · simp only [if_neg hit]
      exact analyticAt_const
  filter_upwards [Filter.eventually_all.mpr localEq] with P all y hy
  refine ⟨fun j => all j y hy,fun w => ?_⟩
  obtain ⟨_,a,rfl⟩ := y
  change adelic K (act f t n w).val (a,b) = _
  rw [word_read, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← sheet_read]
  by_cases hit : chosen t n j = w
  · rw [if_pos hit,if_pos hit]
    exact all j (point a) hy
  rw [if_neg hit,if_neg hit,mul_zero]

theorem all_sheets :
    ∃ (x y : ℝ) (base : Space), ATG.IndependentPair x y ∧
      ∀ u : LinearMap.ker (atMark x y),
      let g := base + u.val
      atMark x y g = 1 ∧
      ∀ (t : ℕ → GroupAt) (n : ℕ), (∀ j : Paths t n, (∃ h : Thread (forget t), h.val n = j) ∧
        Continuous (adelic (level t n) (sheet g t n j).val) ∧
        adelic (level t n) (sheet g t n j).val ≠ 0 ∧
        ∀ b : GroupAt, ∀ z : FrameOrbit ℚ,
          ∃ G : (InfinitePlace ℚ → Frame) → ℂ, AnalyticAt ℂ G z.val.1 ∧
            ∀ᶠ P in 𝓝 z.val.1, ∀ r : FrameOrbit ℚ, r.val.1 = P →
              (sheet g t n j).val.val r b = r.val.2^3 * G P) ∧
      ∀ w : Word n, adelic K (act g t n w).val =
        ∑ j : Paths t n, if chosen t n j = w then adelic (level t n) (sheet g t n j).val else 0 := by
  obtain ⟨x,y,base,indep,_,full⟩ := continuous_family
  refine ⟨x,y,base,indep,fun u => ?_⟩
  intro g
  obtain ⟨one,_,nz,_⟩ := full u
  refine ⟨one,fun t n => ⟨fun j => ?_,fun w => ?_⟩⟩
  · refine ⟨(path_survival t).2.2 n j,adelic_cont _ _ (translationLevel_open (move t n)),
      ?_,fun b z => (sheet g t n j).property b z⟩
    intro vanish
    apply nz
    funext a
    have eq := sheet_read g t n j (a * (1,move t n j)⁻¹)
    rw [vanish,inv_mul_cancel_right] at eq
    exact eq.symm
  funext a
  rw [word_read,Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hit : chosen t n j = w
  · rw [if_pos hit,if_pos hit,sheet_read]
  rw [if_neg hit,if_neg hit]
  rfl

private theorem identity_path (n : ℕ) : move t n (skip t n) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

def BasisAt {A : Surface.Variety} (M : Model A) (bad : Finset Place)
    (h : Thread (allDown M bad)) (x y : ℝ) (g : Space)
    (t : ℕ → GroupAt) (n : ℕ) : Prop :=
        ∃ (J : Finset (Paths t n)) (B : ↥J → analyticSections (level t n)),
          LinearIndependent ℂ (fun j => (B j).val) ∧
          (∃ j : ↥J, j.val = skip t n ∧
            (B j).val.val (point (ATG.origin x y)) 1 = 1) ∧
          (∀ j : ↥J, (∃ h : Thread (forget t), h.val n = j.val) ∧
            B j = sheet g t n j.val ∧ Continuous (adelic (level t n) (B j).val) ∧
            adelic (level t n) (B j).val ≠ 0 ∧
            ∀ v : Site bad, sectionHecke (level t n) (heckeElement ℚ 1 bad (v,0)) (B j).val =
              readings M bad h (v,0) • (B j).val) ∧
          (∀ j, (sheet g t n j).val ∈ Submodule.span ℂ (Set.range fun i => (B i).val)) ∧
          (∀ w : Word n, adelic K (act g t n w).val ∈
            Submodule.span ℂ (Set.range fun i => adelic (level t n) (B i).val))

/-- The same mark and the same input section work for every directive
sequence and horizon. Each retained basis element satisfies the central
Hecke equation at every good place on the given point-count thread. -/
theorem analytic_basis {A : Surface.Variety} (M : Model A) (bad : Finset Place)
    (h : Thread (allDown M bad)) :
    ∃ (x y : ℝ) (base : Space), ATG.IndependentPair x y ∧
      ∀ u : LinearMap.ker (atMark x y),
        let g := base + u.val
        atMark x y g = 1 ∧ Continuous (adelic K g.val) ∧ adelic K g.val ≠ 0 ∧
        ∀ t n, BasisAt M bad h x y g t n := by
  obtain ⟨x,y,base,indep,family⟩ := all_sheets
  refine ⟨x,y,base,indep,fun u => ?_⟩
  intro g
  obtain ⟨one,inputs⟩ := family u
  have live : adelic K g.val ≠ 0 := fun eq =>
    one_ne_zero (one.symm.trans (congrFun eq (ATG.origin x y,1)))
  refine ⟨one,adelic_cont K g four_open,live,fun t n => ?_⟩
  obtain ⟨paths,words⟩ := inputs t n
  let V (j : Paths t n) := (sheet g t n j).val
  have unit : (V (skip t n)).val (point (ATG.origin x y)) 1 = 1 := by
    change g.val.val (point (ATG.origin x y)) (1 * move t n (skip t n)) = 1
    rw [identity_path,one_mul]
    exact one
  have seed : LinearIndepOn ℂ V {skip t n} := by
    apply LinearIndepOn.singleton
    intro zero
    rw [zero] at unit
    exact one_ne_zero (α := ℂ) unit.symm
  obtain ⟨S,_,keep,span,ind⟩ := exists_linearIndepOn_extension seed (Set.subset_univ _)
  let J := S.toFinset
  let B (i : ↥J) := sheet g t n i.val
  have eq : (↑J : Set (Paths t n)) = S := Set.coe_toFinset S
  have basis : LinearIndepOn ℂ V (↑J : Set (Paths t n)) := eq.symm ▸ ind
  have gen (j : Paths t n) : V j ∈ Submodule.span ℂ (Set.range fun i => (B i).val) := by
    have same : Set.range (fun i => (B i).val) = V '' S := by
      ext z
      constructor
      · rintro ⟨i,rfl⟩
        exact ⟨i.val,Set.mem_toFinset.mp i.property,rfl⟩
      rintro ⟨i,hi,rfl⟩
      exact ⟨⟨i,Set.mem_toFinset.mpr hi⟩,rfl⟩
    rw [same]
    exact span ⟨j,Set.mem_univ _,rfl⟩
  refine ⟨J,B,basis,⟨⟨_,Set.mem_toFinset.mpr (keep (Set.mem_singleton _))⟩,rfl,unit⟩,
    fun j => ?_,gen,fun w => ?_⟩
  · obtain ⟨thread,c,live,_⟩ := paths j.val
    refine ⟨thread,rfl,c,live,fun v => ?_⟩
    rw [readings_eq,central_value]
    exact central_operator t n v (B j).val
  rw [words]
  refine Submodule.sum_mem _ fun j _ => ?_
  by_cases h : chosen t n j = w
  · rw [if_pos h]
    have inclusion := Submodule.map_span (adelic (level t n)) (Set.range fun i => (B i).val)
    rw [← Set.range_comp] at inclusion
    simp only [Function.comp_def] at inclusion
    rw [← inclusion]
    exact ⟨V j,gen j,rfl⟩
  rw [if_neg h]
  exact Submodule.zero_mem _

#print axioms common_chart
#print axioms all_sheets
#print axioms analytic_basis
end
end Foundations.NumberTheory.AbelianSurfaces.PointCounts.ContinuousMark
