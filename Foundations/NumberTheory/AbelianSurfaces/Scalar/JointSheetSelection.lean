import Foundations.NumberTheory.AbelianSurfaces.Scalar.SiegelThreePoint

/-! Exact row elimination on a finite family of vectors. Tests may have
arbitrary index type. Each pivot is another vector in the original span,
so this works even when some sheets represent dependent sections. -/
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.SheetSelection
open Submodule
open scoped Classical
noncomputable section

variable {J T V : Type} [AddCommGroup V] [Module ℂ V]
abbrev space (B : J → V) := Submodule.span ℂ (Set.range B)

def step (r : V →ₗ[ℂ] ℂ) (y : V) : V →ₗ[ℂ] V :=
  LinearMap.id - r.smulRight y

def run (row : T → V →ₗ[ℂ] ℂ) : List (T × V) → V →ₗ[ℂ] V
  | [] => LinearMap.id
  | (t,y) :: rest => (run row rest).comp (step (row t) y)

theorem run_cons (row : T → V →ₗ[ℂ] ℂ) (t : T) (y x : V) (rest : List (T × V)) :
    run row ((t,y)::rest) x = run row rest (x - row t x • y) := rfl

theorem step_span (B : J → V) (r : V →ₗ[ℂ] ℂ) (y : V) (hy : y ∈ space B)
    (unit : r y = 1) (x : V) :
    x ∈ space (step r y ∘ B) ↔ x ∈ space B ∧ r x = 0 := by
  constructor
  · intro mem
    induction mem using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨j,rfl⟩ := hv
      change B j - r (B j) • y ∈ space B ∧ r (B j - r (B j) • y) = 0
      refine ⟨(space B).sub_mem (subset_span (Set.mem_range_self j)) ((space B).smul_mem _ hy),?_⟩
      rw [map_sub,map_smul,unit,smul_eq_mul,mul_one,sub_self]
    | zero => exact ⟨(space B).zero_mem,map_zero _⟩
    | add a b _ _ ha hb =>
      exact ⟨(space B).add_mem ha.1 hb.1,by rw [map_add,ha.2,hb.2,zero_add]⟩
    | smul a u _ hu =>
      exact ⟨(space B).smul_mem a hu.1,by rw [map_smul,hu.2,smul_zero]⟩
  rintro ⟨hx,van⟩
  have sub : space B ≤ (space (step r y ∘ B)).comap (step r y) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact subset_span (Set.mem_range_self (f := step r y ∘ B) j)
  have hit : x - r x • y ∈ space (step r y ∘ B) := sub hx
  rwa [van,zero_smul,sub_zero] at hit

/-- Each step eliminates one source index. The remaining span is exactly
the common kernel inside the input span, and the selected tests suffice
for all linear combinations simultaneously. -/
theorem select (row : T → V →ₗ[ℂ] ℂ) (s : Finset J) (B : J → V)
    (support : ∀ j, j ∉ s → B j = 0) :
    ∃ plans : List (T × V), plans.length ≤ s.card ∧
      (∀ ty ∈ plans, ty.2 ∈ space B ∧ row ty.1 ty.2 = 1) ∧
      (∀ x, x ∈ space (run row plans ∘ B) ↔ x ∈ space B ∧ ∀ t, row t x = 0) ∧
      (∀ x ∈ space B, (∀ ty ∈ plans, row ty.1 x = 0) → run row plans x = x) := by
  induction s using Finset.strongInductionOn generalizing B with
  | _ s ih =>
    by_cases done : ∀ j t, row t (B j) = 0
    · refine ⟨[],Nat.zero_le _,by simp,?_,fun _ _ _ => rfl⟩
      intro x
      change x ∈ space B ↔ _
      refine ⟨fun h => ⟨h,fun t => ?_⟩,fun h => h.1⟩
      have sub : space B ≤ LinearMap.ker (row t) := by
        apply Submodule.span_le.mpr
        rintro _ ⟨j,rfl⟩
        exact done j t
      exact sub h
    obtain ⟨j,bad⟩ := not_forall.mp done
    obtain ⟨t,nz⟩ := not_forall.mp bad
    have hj : j ∈ s := by
      by_contra miss
      exact nz (by rw [support _ miss,map_zero])
    let r := row t
    let y := (r (B j))⁻¹ • B j
    have hy : y ∈ space B := (space B).smul_mem _ (subset_span (Set.mem_range_self j))
    have unit : r y = 1 := by rw [show y = (r (B j))⁻¹ • B j from rfl,map_smul,smul_eq_mul,inv_mul_cancel₀ nz]
    let C := step r y ∘ B
    have valid (k) (out : k ∉ s.erase j) : C k = 0 := by
      by_cases same : k = j
      · subst k
        change B j - r (B j) • (r (B j))⁻¹ • B j = 0
        rw [smul_smul,mul_inv_cancel₀ nz,one_smul,sub_self]
      have absent := support k (fun mem => out (Finset.mem_erase.mpr ⟨same,mem⟩))
      rw [show C k = step r y (B k) from rfl,absent,map_zero]
    obtain ⟨rest,bound,pivots,output,fix⟩ := ih _ (Finset.erase_ssubset hj) C valid
    have small (x : V) : x ∈ space C ↔ x ∈ space B ∧ row t x = 0 :=
      step_span B r y hy unit x
    refine ⟨(t,y)::rest, Nat.succ_le_of_lt
      (bound.trans_lt (Finset.card_lt_card (Finset.erase_ssubset hj))),?_,?_,?_⟩
    · intro ty h
      rcases List.mem_cons.mp h with e | mem
      · subst ty
        exact ⟨hy,unit⟩
      obtain ⟨m,u⟩ := pivots ty mem
      exact ⟨((small _).mp m).1,u⟩
    · intro x
      change x ∈ space (run row rest ∘ C) ↔ _
      rw [output,small]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2 t⟩,h.2⟩⟩
    intro x mem hit
    have zero : row t x = 0 := hit (t,y) List.mem_cons_self
    rw [run_cons,zero,zero_smul,sub_zero]
    exact fix x ((small x).mpr ⟨mem,zero⟩) fun z h => hit z (List.mem_cons_of_mem _ h)


/-- A finite list of actual evaluations determines every solution. If a
solution exists, at least one of the corrected input vectors is nonzero.
Redundant coordinates are permitted. -/
theorem complete [Fintype J] (row : T → V →ₗ[ℂ] ℂ) (B : J → V) :
    ∃ plans : List (T × V), plans.length ≤ Fintype.card J ∧
      (∀ ty ∈ plans, ty.2 ∈ space B ∧ row ty.1 ty.2 = 1) ∧
      (∀ j, (∃ a : J → ℂ, ∑ k, a k • B k = run row plans (B j)) ∧
        ∀ t, row t (run row plans (B j)) = 0) ∧
      (∀ x ∈ space B, (∀ ty ∈ plans, row ty.1 x = 0) ↔
        (∀ t, row t x = 0)) ∧
      ((∃ j, run row plans (B j) ≠ 0) ∨
        ∀ x ∈ space B, x ≠ 0 → ∃ ty ∈ plans, row ty.1 x ≠ 0) := by
  obtain ⟨plans,bound,chosen,range,fix⟩ :=
    select row Finset.univ B (fun j h => (h (Finset.mem_univ j)).elim)
  have image (j : J) : run row plans (B j) ∈ space B ∧
      ∀ t, row t (run row plans (B j)) = 0 :=
    (range _).mp (subset_span (Set.mem_range_self (f := run row plans ∘ B) j))
  refine ⟨plans,bound,chosen,fun j =>
    ⟨(Submodule.mem_span_range_iff_exists_fun ℂ).mp (image j).1,(image j).2⟩,?_,?_⟩
  · intro x hx
    refine ⟨fun hit => ?_,fun all z _ => all z.1⟩
    have mem : run row plans x ∈ space (run row plans ∘ B) := by
      have sub : space B ≤ (space (run row plans ∘ B)).comap (run row plans) := by
        apply Submodule.span_le.mpr
        rintro _ ⟨j,rfl⟩
        exact subset_span (Set.mem_range_self (f := run row plans ∘ B) j)
      exact sub hx
    rw [fix x hx hit] at mem
    exact ((range x).mp mem).2
  by_cases live : ∃ j, run row plans (B j) ≠ 0
  · exact Or.inl live
  right
  intro x hx nz
  by_contra! hit
  have all : space B ≤ LinearMap.ker (run row plans) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact not_not.mp (fun ne => live ⟨j,ne⟩)
  exact nz ((fix x hx hit).symm.trans (all hx))

#print axioms select
#print axioms complete
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.SheetSelection
