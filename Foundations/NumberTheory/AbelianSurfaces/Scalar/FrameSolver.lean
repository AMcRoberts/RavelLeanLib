/- Ravel Project, various models
Executable simultaneous frame for dmt:identify. Rank-one elimination
on matrix units computes a generator without selecting an eigenbasis. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.MiddleQuotient

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.TraceComparison
open Matrix
variable {K : Type} [Field K] [DecidableEq K] {n d : ℕ}
abbrev Sq (K : Type) (n : ℕ) := Matrix (Fin n) (Fin n) K
abbrev Row (d n : ℕ) := Fin d × Fin n × Fin n

def indices (n : ℕ) := (List.finRange n).flatMap fun i =>
  (List.finRange n).map fun j => (i,j)

theorem indices_full (z : Fin n × Fin n) : z ∈ indices n := by
  rcases z with ⟨i,j⟩
  simp [indices]

def rows (d n : ℕ) := (List.finRange d).flatMap fun i => (indices n).map fun p => (i,p)

theorem rows_full (r : Row d n) : r ∈ rows d n := by
  rcases r with ⟨i,p⟩
  simp [rows,indices_full]

variable (A B : Fin d → Sq K n)
def residual (r : Row d n) (X : Sq K n) : K :=
  (B r.1 * X - X * A r.1) r.2.1 r.2.2

omit [DecidableEq K] in
theorem residual_step (r : Row d n) (X Y : Sq K n) (c : K) :
    residual A B r (X - c • Y) = residual A B r X - c * residual A B r Y := by
  simp only [residual,mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,
    Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  ring

abbrev Stored (K : Type) (n : ℕ) := Vector (Vector (Vector (Vector K n) n) n) n

def storeColumns (f : Fin n × Fin n → Sq K n) : Stored K n :=
  Vector.ofFn fun i => Vector.ofFn fun j =>
    Vector.ofFn fun x => Vector.ofFn fun y => f (i,j) x y

def readColumns (v : Stored K n) (z : Fin n × Fin n) : Sq K n :=
  Matrix.of fun x y => (((v.get z.1).get z.2).get x).get y

omit [Field K] [DecidableEq K] in
theorem store_read (f : Fin n × Fin n → Sq K n) : readColumns (storeColumns f) = f := by
  funext z
  ext x y
  simp [readColumns,storeColumns]

def stepColumns (r : Row d n) (P : Fin n × Fin n → Sq K n) : Fin n × Fin n → Sq K n :=
  match (indices n).find? (fun j => decide (residual A B r (P j) ≠ 0)) with
  | none => P
  | some k => fun j => P j - (residual A B r (P j) / residual A B r (P k)) • P k

def stored (A B : Fin d → Sq K n) : List (Row d n) → Stored K n
  | [] => storeColumns fun j => Matrix.single j.1 j.2 1
  | r :: rs =>
    let v := stored A B rs
    let P := readColumns v
    match (indices n).find? (fun j => decide (residual A B r (P j) ≠ 0)) with
    | none => v
    | some k => storeColumns (fun j => P j -
        (residual A B r (P j) / residual A B r (P k)) • P k)

def columns (A B : Fin d → Sq K n) (rs : List (Row d n)) := readColumns (stored A B rs)

theorem columns_cons (r : Row d n) (rs : List (Row d n)) :
    columns A B (r::rs) = stepColumns A B r (columns A B rs) := by
  unfold columns stepColumns
  rw [stored]
  cases e : (indices n).find? (fun j => decide (residual A B r (readColumns (stored A B rs) j) ≠ 0))
  · rfl
  · exact store_read _

omit [DecidableEq K] in
theorem residual_sum (r : Row d n) (P : Fin n × Fin n → Sq K n) (X : Sq K n) :
    residual A B r (∑ j, X j.1 j.2 • P j) =
    ∑ j, X j.1 j.2 * residual A B r (P j) := by
  simp only [residual,Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc,
    Matrix.sub_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,mul_sub,Finset.sum_sub_distrib]

/-- Every solution is reproduced with its own original entries. -/
theorem columns_spec (rs : List (Row d n)) :
    (∀ r ∈ rs, ∀ j, residual A B r (columns A B rs j) = 0) ∧
    ∀ X : Sq K n, (∀ r ∈ rs, residual A B r X = 0) →
      ∑ j, X j.1 j.2 • columns A B rs j = X := by
  induction rs with
  | nil =>
    refine ⟨by simp, fun X _ => ?_⟩
    ext i j
    simp [columns,stored,store_read,Matrix.sum_apply,Matrix.single_apply,Fintype.sum_prod_type,ite_and]
  | cons r rs ih =>
    let P := columns A B rs
    rw [columns_cons,stepColumns]
    cases e : (indices n).find? (fun j => decide (residual A B r (columns A B rs j) ≠ 0)) with
    | none =>
      have z : ∀ j, residual A B r (P j) = 0 := by
        intro j
        have h := List.find?_eq_none.mp e j (indices_full j)
        simpa [P] using h
      refine ⟨?_,fun X h => ih.2 X (fun t ht => h t (List.mem_cons_of_mem _ ht))⟩
      intro t ht j
      rcases List.mem_cons.mp ht with rfl|m
      · exact z j
      · exact ih.1 t m j
    | some k =>
      have nz : residual A B r (P k) ≠ 0 := by
        have h := List.find?_some e
        simpa [P] using h
      constructor
      · intro t ht j
        rw [residual_step]
        rcases List.mem_cons.mp ht with h|m
        · subst t
          rw [div_mul_cancel₀ _ nz,sub_self]
        · rw [ih.1 t m,ih.1 t m,mul_zero,sub_zero]
      · intro X h
        have keep := ih.2 X (fun t ht => h t (List.mem_cons_of_mem _ ht))
        have z : ∑ j, X j.1 j.2 * residual A B r (P j) = 0 := by
          rw [← residual_sum]
          change residual A B r (∑ j, X j.1 j.2 • columns A B rs j) = 0
          rw [keep]; exact h r (by simp)
        simp only [smul_sub,smul_smul,Finset.sum_sub_distrib,← Finset.sum_smul,
          ← mul_div_assoc,← Finset.sum_div]
        rw [keep]
        unfold P at z
        rw [z,zero_div,zero_smul,sub_zero]

def solveFrame (A B : Fin d → Sq K n) : Option (Sq K n) :=
  let v := stored A B (rows d n)
  let P := readColumns v
  ((indices n).find? fun j => decide (P j ≠ 0)).map P

theorem solveFrame_sound {X : Sq K n} (h : solveFrame A B = some X) :
    X ≠ 0 ∧ ∀ i, B i * X = X * A i := by
  unfold solveFrame at h
  dsimp only at h
  obtain ⟨j,hj,rfl⟩ := Option.map_eq_some_iff.mp h
  have nz := List.find?_some hj
  refine ⟨by simpa using nz,fun i => sub_eq_zero.mp ?_⟩
  ext a b
  exact (columns_spec A B (rows d n)).1 (i,a,b) (rows_full _) j

theorem solveFrame_complete (X : Sq K n) (nz : X ≠ 0) (eq : ∀ i, B i * X = X * A i) :
    (solveFrame A B).isSome = true := by
  unfold solveFrame
  change (((indices n).find? fun j => decide (columns A B (rows d n) j ≠ 0)).map (columns A B (rows d n))).isSome = true
  cases e : (indices n).find? (fun j => decide (columns A B (rows d n) j ≠ 0)) with
  | some => rfl
  | none =>
    have z (j) : columns A B (rows d n) j = 0 := by
      simpa using List.find?_eq_none.mp e j (indices_full j)
    have keep := (columns_spec A B (rows d n)).2 X (by
      intro r _
      simp [residual,eq])
    exact False.elim (nz (by simpa [z] using keep.symm))

theorem solveFrame_basis [NeZero n] (size : Fintype.card (Fin d) =
    Fintype.card (Fin n) * Fintype.card (Fin n)) (good : (gram A).det ≠ 0)
    (pairs : gram A = gram B)
    (triples : ∀ i j, probes A (A i*A j) = probes B (B i*B j)) :
    ∃ X, solveFrame A B = some X ∧ IsUnit X ∧
      ∀ Y Z, probes A Y = probes B Z → Z * X = X * Y := by
  obtain ⟨U,base,read⟩ := one_frame A B size good pairs triples
  have h := solveFrame_complete A B U.val U.ne_zero base
  obtain ⟨X,hx⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨nz,inter⟩ := solveFrame_sound A B hx
  have comm (i) : A i * ((↑U⁻¹ : Sq K n) * X) = (↑U⁻¹ : Sq K n) * X * A i := by
    apply U.isUnit.mul_right_inj.mp
    rw [← Matrix.mul_assoc,← base,Matrix.mul_assoc,← Matrix.mul_assoc U.val,Units.mul_inv,one_mul,inter,← Matrix.mul_assoc U.val,← Matrix.mul_assoc U.val,Units.mul_inv,one_mul]
  obtain ⟨c,hc⟩ := centralizer A size good _ comm
  have ex : X = c • U.val := by
    have e := congrArg (fun M => U.val * M) hc
    simpa [← Matrix.mul_assoc,Matrix.scalar_apply,← Matrix.smul_eq_mul_diagonal] using e
  have cn : c ≠ 0 := fun z => nz (by rw [ex,z,zero_smul])
  refine ⟨X,hx,?_,?_⟩
  · rw [ex,Algebra.smul_def]
    exact ((isUnit_iff_ne_zero.mpr cn).map (algebraMap K (Sq K n))).mul U.isUnit
  · intro Y Z he
    rw [ex,mul_smul_comm,smul_mul_assoc,read _ _ he]

/-- Compute the intertwiner directly from the word comparison. -/
theorem solve_words {G J : Type} [Group G] [NeZero n]
    (ρ σ : G →* Sq K n) (a : Fin d → G) (u : J → G)
    (size : d = n*n) (good : (gram (ρ ∘ a)).det ≠ 0) (eq : testsAgree ρ σ a u) :
    ∃ X, solveFrame (ρ ∘ a) (σ ∘ a) = some X ∧ IsUnit X ∧
      (∀ i, σ (a i) * X = X * ρ (a i)) ∧ ∀ j, σ (u j) * X = X * ρ (u j) := by
  have pairs : gram (ρ ∘ a) = gram (σ ∘ a) := by
    ext i j
    simpa only [gram,of_apply,Function.comp_apply,testWord,map_mul] using eq (.inl (j,i))
  have triples (i j : Fin d) : probes (ρ ∘ a) (ρ (a i) * ρ (a j)) =
      probes (σ ∘ a) (σ (a i) * σ (a j)) := by
    funext k
    simpa only [probes,Function.comp_apply,testWord,map_mul] using eq (.inr (.inl (i,j,k)))
  obtain ⟨X,h,unit,read⟩ := solveFrame_basis _ _ (by simpa using size) good pairs triples
  refine ⟨X,h,unit,(solveFrame_sound _ _ h).2,fun j => read _ _ ?_⟩
  funext i
  simpa only [probes,Function.comp_apply,testWord,map_mul] using eq (.inr (.inr (j,i)))


theorem solve_places {G J : Type} [Group G] [NeZero n]
    [TopologicalSpace K] [T2Space K] [IsTopologicalRing K]
    {Λ : Type} {H : Λ → Type} [∀ l, Group (H l)] [∀ l, TopologicalSpace (H l)]
    (ρ σ : G →* Matrix (Fin n) (Fin n) K) (a : Fin d → G) (u : J → G)
    (size : d = n*n)
    (good : (gram (ρ ∘ a)).det ≠ 0) (eq : testsAgree ρ σ a u)
    (L T : Matrix (Fin n) (Fin n) K) (s : IsUnit L) (t : IsUnit T) (μ : Fin d → K)
    (left : ∀ i, (ρ (a i))ᵀ * L * ρ (a i) = μ i • L)
    (right : ∀ i, (σ (a i))ᵀ * T * σ (a i) = μ i • T)
    (ι : ∀ l, H l →* G) (cr : ∀ l, Continuous (ρ.comp (ι l)))
    (cs : ∀ l, Continuous (σ.comp (ι l)))
    (dense : ∀ l, Dense (Subgroup.closure {g : H l | ι l g ∈ Set.range u} : Set (H l))) :
    ∃ (P : (Matrix (Fin n) (Fin n) K)ˣ) (c : K), solveFrame (ρ ∘ a) (σ ∘ a) = some P.val ∧
      c ≠ 0 ∧ P.valᵀ*T*P.val = c • L ∧
      ∀ l g, σ (ι l g) * P.val = P.val * ρ (ι l g) := by
  obtain ⟨X,hx,unit,base,extra⟩ := solve_words ρ σ a u size good eq
  obtain ⟨P,rfl⟩ := unit
  have change (i : Fin d) : (ρ (a i))ᵀ * (P.valᵀ*T*P.val) * ρ (a i) = μ i • (P.valᵀ*T*P.val) := by
    have tr : (ρ (a i))ᵀ * P.valᵀ = P.valᵀ * (σ (a i))ᵀ := by
      rw [← transpose_mul,← transpose_mul,base]
    calc
      _ = (ρ (a i))ᵀ * P.valᵀ * T * (P.val * ρ (a i)) := by simp only [Matrix.mul_assoc]
      _ = P.valᵀ * ((σ (a i))ᵀ * T * σ (a i)) * P.val := by
        rw [tr,← base i]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [right,mul_smul_comm,smul_mul_assoc]
  have inv (i : Fin d) : IsUnit ((ρ ∘ a) i) := (Group.isUnit (a i)).map ρ
  obtain ⟨c,nz,form⟩ := form_unique _ (by simpa using size) good inv L _ s
    ((((isUnit_transpose _).mpr P.isUnit).mul t).mul P.isUnit) μ left change
  refine ⟨P,c,hx,nz,form,fun l => local_group _ _ (cr l) (cs l) P.val _ (dense l) ?_⟩
  rintro g ⟨j,hj⟩
  change σ (ι l g) * P.val = P.val * ρ (ι l g)
  rw [← hj]
  exact extra j
end Foundations.NumberTheory.AbelianSurfaces.Scalar.TraceComparison
