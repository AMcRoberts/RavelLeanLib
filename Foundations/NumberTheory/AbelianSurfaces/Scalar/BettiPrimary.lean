/- Ravel Project, various models
Construct the primary directly from the geometric operators.
The word filtration is defined for any index type. It does not
require choosing a finite generating set for the Hecke algebra. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.BettiAnalytic
import Foundations.NumberTheory.AbelianSurfaces.Scalar.BettiReturn
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Betti
noncomputable section

section Filtration
variable {S M : Type} [AddCommGroup M] [Module ℂ M] (T : S → Module.End ℂ M)

def layers : ℕ → Submodule ℂ M
  | 0 => ⊥
  | n+1 => ⨅ s, (layers n).comap (T s)

theorem layers_step (x : M) (n : ℕ) :
    x ∈ layers T (n+1) ↔ ∀ s, T s x ∈ layers T n := by
  rw [layers,Submodule.mem_iInf]
  rfl

theorem layers_mono : Monotone (layers T) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => rw [layers]; exact bot_le
  | succ n ih =>
    intro x hx
    exact (layers_step T x _).mpr fun s => ih ((layers_step T x _).mp hx s)

def primarySpace := ⨆ n, layers T n

theorem primary_mem (x : M) : x ∈ primarySpace T ↔ ∃ n, x ∈ layers T n :=
  Submodule.mem_iSup_of_directed (layers T) ((layers_mono T).directed_le)

theorem primary_stable (s : S) (x : M) (h : x ∈ primarySpace T) : T s x ∈ primarySpace T := by
  obtain ⟨n,hn⟩ := (primary_mem T x).mp h
  exact (primary_mem T _).mpr ⟨n,(layers_step T x n).mp
    (layers_mono T (Nat.le_succ n) hn) s⟩

def centeredAction (s : S) : Module.End ℂ (primarySpace T) :=
  (T s).restrict (primary_stable T s)

theorem joint_eigen {N : Type} [AddCommGroup N] (edge : primarySpace T →+ N)
    (stable : ∀ s x, edge x = 0 → edge (centeredAction T s x) = 0)
    (x : primarySpace T) (live : x ≠ 0) (van : edge x = 0) :
    ∃ y : primarySpace T, y ≠ 0 ∧ edge y = 0 ∧ ∀ s, T s y.val = 0 := by
  obtain ⟨n,hn⟩ := (primary_mem T _).mp x.property
  induction n generalizing x with
  | zero =>
    rw [layers,Submodule.mem_bot] at hn
    exact (live (Subtype.ext hn)).elim
  | succ n ih =>
    by_cases h : ∀ s, T s x.val = 0
    · exact ⟨x,live,van,h⟩
    · obtain ⟨s,hs⟩ := not_forall.mp h
      exact ih (centeredAction T s x) (fun e => hs (congrArg Subtype.val e))
        (stable s x van) ((layers_step T _ n).mp hn s)
def shiftBy (u : S → ℂ) (s : S) : Module.End ℂ M := T s - u s • (1 : Module.End ℂ M)

theorem shiftBy_eq (u : S → ℂ) (s : S) (x : M) (h : shiftBy T u s x = 0) : T s x = u s • x := by
  exact sub_eq_zero.mp h

end Filtration

variable {F S : Type} [Field F] [NumberField F] (level : Subgroup (FinitePart F))
    (place : S → FinitePart F) [∀ s, Fintype (Sheets level (place s))] (eigen : S → ℂ)

def shifted (s : S) : Module.End ℂ (analyticSections level) :=
  shiftBy (M := ↥(analyticSections level)) (fun i => analyticHecke level (place i)) eigen s

abbrev analyticPrimary := ↥(primarySpace (M := ↥(analyticSections level)) (shifted level place eigen))

theorem recover_analytic {N : Type} [AddCommGroup N]
    (edge : analyticPrimary level place eigen →+ N)
    (stable : ∀ s x, edge x = 0 →
      edge (centeredAction (M := ↥(analyticSections level)) (shifted level place eigen) s x) = 0)
    (x : analyticPrimary level place eigen) (live : x ≠ 0) (van : edge x = 0) :
    ∃ y : analyticPrimary level place eigen, edge y = 0 ∧
      adelic level y.val.val ≠ 0 ∧
      (∀ s, sectionHecke level (place s) y.val.val = eigen s • y.val.val) ∧
      ∃ J, realizes level y.val.val J := by
  obtain ⟨y,nz,hy,hit⟩ := joint_eigen (M := ↥(analyticSections level)) (shifted level place eigen) edge stable x live van
  have n : y.val.val ≠ 0 := fun h => nz (Subtype.ext (Subtype.ext h))
  refine ⟨y,hy,fun h => n (adelic_injective level (h.trans (map_zero _).symm)),?_,
    section_constituent level y.val.val n⟩
  intro s
  apply sub_eq_zero.mp
  exact congrArg (fun g : analyticSections level => g.val) (hit s)

variable {R K T J W L V Q : Type} [CommRing R] [Field K]
  [Fintype T] [Fintype J] [DecidableEq J] [Fintype W] [Fintype V] [Fintype L]
theorem analytic_return [IsDomain R] [IsNoetherianRing R]
    (C : W × W → T → R) (A : L × V → T × J → R) (q : Q → T × J → R)
    (dense : ∀ d : R, d ≠ 0 → ∃ φ : R →+* K, φ d ≠ 0 ∧ ArithmeticPoint φ C A q)
    (I : Ideal R) (proper : I ≠ ⊤)
    {P H : ℕ → Type} [∀ j, AddCommGroup (P j)] [∀ j, AddCommGroup (H j)]
    (E : ∀ j, P j →+ (L → H j))
    (diagrams : ∀ j : ℕ, Diagram C A q (Ideal.Quotient.mk (I^(j+1))) (E (j+1)))
    {N : Type} [AddCommGroup N]
    (index : ℕ → Type) (edge : analyticPrimary level place eigen →+ N)
    (down : ∀ j, P (j+1) →+ P j) (restrict : ∀ j, (L → H (j+1)) →+ (L → H j))
    (layer : ∀ j, (index j → analyticPrimary level place eigen) →+ P (j+1))
    (adjacent : ∀ j, (index j → N) →+ (L → H (j+1)))
    (base : ∀ p : P 0, p = 0)
    (exactP : ∀ j p, down j p = 0 → ∃ x, layer j x = p)
    (injH : ∀ j, Function.Injective (adjacent j))
    (naturality : ∀ j p, E j (down j p) = restrict j (E (j+1) p))
    (graded : ∀ j x, E (j+1) (layer j x) = adjacent j (fun i => edge (x i)))
    (stable : ∀ s x, edge x = 0 →
      edge (centeredAction (M := ↥(analyticSections level)) (shifted level place eigen) s x) = 0) :
    ∃ y : analyticPrimary level place eigen, edge y = 0 ∧
      adelic level y.val.val ≠ 0 ∧
      (∀ s, sectionHecke level (place s) y.val.val = eigen s • y.val.val) ∧
      ∃ J, realizes level y.val.val J := by
  obtain ⟨j,y,b,c,h,hit⟩ := arithmetic_to_jet C A q dense I proper
  obtain ⟨p,nz,closed⟩ := (diagrams j).specialize y b c h hit
  obtain ⟨v,nv,ev⟩ := descend (V := analyticPrimary level place eigen) (W := N) index E edge down restrict layer adjacent base
    (j+1) (fun k _ => exactP k) (fun k _ => injH k)
    (fun k _ => naturality k) (fun k _ => graded k) p nz closed
  exact recover_analytic level place eigen edge stable v nv ev
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Betti
