import Foundations.Substitutions.Dynamics.NativeFiniteReturnAffine

/-! Rational occurrence chains over a finite count phase group. The
subdivision operator follows literal substitution paths, including when
the count phase action is noninvertible. -/

namespace PisotSpec.Subst.RationalReturnChain

open Finset

abbrev Chain (A G : Type*) := G × A → ℚ

section Push

variable {I J K : Type*} [Fintype I]

noncomputable def push (f : I → J) : (I → ℚ) →ₗ[ℚ] (J → ℚ) := by
  classical
  exact ∑ i, (LinearMap.proj i).smulRight (Pi.single (f i) (1 : ℚ))

theorem push_single [DecidableEq I] [DecidableEq J] (f : I → J) (i : I) (c : ℚ) :
    push f (Pi.single i c) = Pi.single (f i) c := by
  classical
  simp only [push, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
    Pi.single_apply, ite_smul, zero_smul]
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ i)]
  funext j
  by_cases h : j = f i <;> simp [h]

theorem push_comp [Fintype J] (f : I → J) (g : J → K) :
    (push g).comp (push f) = push (g ∘ f) := by
  classical
  apply LinearMap.pi_ext
  intro i c
  simp only [LinearMap.comp_apply, push_single, Function.comp_apply]

theorem push_id : push (id : I → I) = LinearMap.id := by
  classical
  apply LinearMap.pi_ext
  intro i c
  rw [push_single]
  rfl

end Push

section Words

variable {A G H : Type*} [Group G] [Group H] [Fintype A] [Fintype G]

noncomputable def indicator (g : G) (a : A) : Chain A G := by
  classical
  exact Pi.single (g,a) 1

omit [Group G] [Fintype A] [Fintype G] in
private theorem single_eq_smul_indicator [DecidableEq (G × A)]
    (g : G) (a : A) (c : ℚ) : Pi.single (g,a) c = c • indicator g a := by
  funext j
  by_cases hj : j = (g,a) <;> simp [indicator, hj]

def phase (step : A → G) (w : List A) : G := (w.map step).prod

omit [Fintype A] [Fintype G] in
@[simp] theorem phase_append (step : A → G) (u v : List A) :
    phase step (u ++ v) = phase step u * phase step v := by
  simp [phase]

noncomputable def wordChain (step : A → G) (g : G) : List A → Chain A G
  | [] => 0
  | a :: w => indicator g a + wordChain step (g * step a) w

omit [Fintype A] [Fintype G] in
theorem wordChain_append (step : A → G) (g : G) (u v : List A) :
    wordChain step g (u ++ v) = wordChain step g u + wordChain step (g * phase step u) v := by
  induction u generalizing g with
  | nil => simp [wordChain, phase]
  | cons a u ih => simp [wordChain, phase, ih, mul_assoc, add_assoc]

noncomputable def translate (g : G) : Chain A G →ₗ[ℚ] Chain A G :=
  push (fun e : G × A => (g * e.1, e.2))

noncomputable def project (q : G →* H) : Chain A G →ₗ[ℚ] Chain A H :=
  push (fun e : G × A => (q e.1, e.2))

theorem translate_indicator (g h : G) (a : A) :
    translate g (indicator h a) = indicator (g*h) a := by
  classical
  exact push_single _ _ _

theorem project_indicator (q : G →* H) (g : G) (a : A) :
    project q (indicator g a) = indicator (q g) a := by
  classical
  exact push_single _ _ _

theorem translate_wordChain (step : A → G) (g h : G) (w : List A) :
    translate g (wordChain step h w) = wordChain step (g*h) w := by
  induction w generalizing h with
  | nil => simp [wordChain]
  | cons a w ih => simp only [wordChain, map_add, translate_indicator, ih, mul_assoc]

@[simp] theorem translate_one : translate (1 : G) = (LinearMap.id : Chain A G →ₗ[ℚ] _) := by
  unfold translate
  have h : (fun e : G × A => (1 * e.1, e.2)) = id := by
    funext e
    simp
  rw [h, push_id]

theorem translate_mul (g h : G) (C : Chain A G) :
    translate (g*h) C = translate g (translate h C) := by
  have he : translate (g*h) = (translate g (A := A)).comp (translate h) := by
    unfold translate
    rw [push_comp]
    congr 1
    funext e
    simp [mul_assoc]
  exact LinearMap.congr_fun he C

theorem project_wordChain (q : G →* H) (step : A → G) (g : G) (w : List A) :
    project q (wordChain step g w) = wordChain (q ∘ step) (q g) w := by
  induction w generalizing g with
  | nil => simp [wordChain]
  | cons a w ih => simp only [wordChain, map_add, project_indicator, ih, map_mul, Function.comp_apply]

theorem project_translate [Fintype H] (q : G →* H) (g : G) (C : Chain A G) :
    project q (translate g C) = translate (q g) (project q C) := by
  have he : (project q (A := A)).comp (translate g) = (translate (q g)).comp (project q) := by
    unfold project translate
    rw [push_comp, push_comp]
    congr 1
    funext e
    simp [map_mul]
  exact LinearMap.congr_fun he C

/-- Subdivision sends each directed letter edge to the literal
substitution word at the inflated position. -/
noncomputable def subdivide (move : G →* G) (img : A → List A) (step : A → G) :
    Chain A G →ₗ[ℚ] Chain A G :=
  ∑ i : G × A, (LinearMap.proj i).smulRight (wordChain step (move i.1) (img i.2))

theorem subdivide_indicator (move : G →* G) (img : A → List A) (step : A → G) (g : G) (a : A) :
    subdivide move img step (indicator g a) = wordChain step (move g) (img a) := by
  classical
  simp only [subdivide, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
    indicator, Pi.single_apply, ite_smul, one_smul, zero_smul]
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]

theorem subdivide_wordChain (move : G →* G) (img : A → List A) (step : A → G)
    (compat : ∀ a, move (step a) = phase step (img a)) (g : G) (w : List A) :
    subdivide move img step (wordChain step g w) =
      wordChain step (move g) (w.flatMap img) := by
  induction w generalizing g with
  | nil => simp [wordChain]
  | cons a w ih =>
    rw [wordChain, map_add, subdivide_indicator, ih, map_mul, compat a,
      List.flatMap_cons, wordChain_append]

theorem subdivide_translate (move : G →* G) (img : A → List A) (step : A → G)
    (g : G) (C : Chain A G) :
    subdivide move img step (translate g C) = translate (move g) (subdivide move img step C) := by
  classical
  have he : (subdivide move img step).comp (translate g) =
      (translate (move g)).comp (subdivide move img step) := by
    apply LinearMap.pi_ext
    intro i c
    obtain ⟨h,a⟩ := i
    rw [single_eq_smul_indicator h a c]
    simp only [LinearMap.comp_apply, map_smul, translate_indicator, subdivide_indicator,
      translate_wordChain, map_mul]
  exact LinearMap.congr_fun he C

theorem project_subdivide [Fintype H] (q : G →* H)
    (move : G →* G) (moveQ : H →* H) (commutes : ∀ g, q (move g) = moveQ (q g))
    (img : A → List A) (step : A → G) (C : Chain A G) :
    project q (subdivide move img step C) =
      subdivide moveQ img (q ∘ step) (project q C) := by
  classical
  have he : (project q).comp (subdivide move img step) =
      (subdivide moveQ img (q ∘ step)).comp (project q) := by
    apply LinearMap.pi_ext
    intro i c
    obtain ⟨g,a⟩ := i
    rw [single_eq_smul_indicator g a c]
    simp only [LinearMap.comp_apply, map_smul, subdivide_indicator, project_wordChain,
      project_indicator, commutes]
  exact LinearMap.congr_fun he C

/-- Update the chain when cutting at the two literal prefixes of an
already inflated pair. -/
noncomputable def twoSided (step : A → G) (u v : List A) (d : G) (C : Chain A G) :
    Chain A G :=
  translate (phase step u)⁻¹ (C - wordChain step 1 u + translate d (wordChain step 1 v))

omit [Fintype A] [Fintype G] in
theorem phase_project (q : G →* H) (step : A → G) (w : List A) :
    q (phase step w) = phase (q ∘ step) w := by
  simp [phase, map_list_prod, List.map_map, Function.comp_def]

theorem twoSided_project [Fintype H] (q : G →* H) (step : A → G)
    (u v : List A) (d : G) (C : Chain A G) :
    project q (twoSided step u v d C) = twoSided (q ∘ step) u v (q d) (project q C) := by
  simp only [twoSided, project_translate, map_add, map_sub, project_wordChain,
    map_one, map_inv, phase_project]

/-- In a quotient where the intervening period closes, changing cuts
adds the shifted literal cycle difference to the output chain. -/
theorem twoSided_closedExtension (step : A → G) (u v x y : List A)
    (d : G) (C : Chain A G) (hx : phase step x = 1) :
    twoSided step (u ++ x) (v ++ y) d C =
      twoSided step u v d C -
        wordChain step 1 x +
        wordChain step ((phase step u)⁻¹ * d * phase step v) y := by
  simp only [twoSided, phase_append, hx, mul_one, wordChain_append, one_mul, map_add, map_sub]
  simp only [translate_wordChain, inv_mul_cancel, mul_assoc]
  rw [← mul_assoc ((phase step u)⁻¹) d (phase step v)]
  abel

/-- A literal cycle difference gives uniform separation over ℚ. This
works for every candidate origin in the affine register space. -/
theorem twoSided_uniform_separation [Fintype H] (q : G →* H) (step : A → G)
    (u v x y : List A) (d : G)
    (hx : q (phase step x) = 1)
    (separate : wordChain (q ∘ step) 1 x ≠
      wordChain (q ∘ step) (q ((phase step u)⁻¹ * d * phase step v)) y) :
    ∀ C : Chain A G, twoSided step (u ++ x) (v ++ y) d C ≠ twoSided step u v d C := by
  intro C h
  have he := congrArg (project q (A := A)) h
  rw [twoSided_project, twoSided_project,
    twoSided_closedExtension _ _ _ _ _ _ _ ((phase_project q step x).symm.trans hx)] at he
  apply separate
  simp only [map_mul, map_inv, phase_project]
  have hzero := congrArg (fun z => z - twoSided (q ∘ step) u v (q d) (project q C)) he
  rw [sub_self] at hzero
  have hsub : wordChain (q ∘ step) ((phase (q ∘ step) u)⁻¹ * q d * phase (q ∘ step) v) y -
      wordChain (q ∘ step) 1 x = 0 := by
    calc
      _ = (_ - _ + _ - _) := by
        abel
      _ = 0 := hzero
  exact (sub_eq_zero.mp hsub).symm

/-- The literal one-step cut acts on artificial chains and word chains
by the same rule. Its projection depends only on projected count phases. -/
theorem projected_step [Fintype H] (q : G →* H)
    (move : G →* G) (moveQ : H →* H) (commutes : ∀ g, q (move g) = moveQ (q g))
    (img : A → List A) (step : A → G) (u v : List A) (d : G) (C : Chain A G) :
    project q (twoSided step u v (move d) (subdivide move img step C)) =
      twoSided (q ∘ step) u v (moveQ (q d))
        (subdivide moveQ img (q ∘ step) (project q C)) := by
  rw [twoSided_project, project_subdivide q move moveQ commutes, commutes]

/-- The signed occurrence chain of two actual words whose starts have
relative phase `d`. -/
noncomputable def pairedChain (step : A → G) (d : G) (plus minus : List A) : Chain A G :=
  wordChain step 1 plus - wordChain step d minus

/-- Re-emission on the signed chain of literal words is exactly
substitution followed by the two indexed prefix cuts. -/
theorem pairedChain_step (move : G →* G) (img : A → List A) (step : A → G)
    (compat : ∀ a, move (step a) = phase step (img a))
    (d : G) (plus minus u v plus' minus' : List A)
    (cutPlus : plus.flatMap img = u ++ plus')
    (cutMinus : minus.flatMap img = v ++ minus') :
    twoSided step u v (move d) (subdivide move img step (pairedChain step d plus minus)) =
      pairedChain step ((phase step u)⁻¹ * move d * phase step v) plus' minus' := by
  simp only [twoSided, pairedChain, map_sub, subdivide_wordChain _ _ _ compat,
    cutPlus, cutMinus, map_one, wordChain_append, one_mul, map_add, translate_wordChain]
  simp only [inv_mul_cancel, mul_assoc, mul_one]
  rw [← mul_assoc ((phase step u)⁻¹) (move d) (phase step v)]
  abel

/-- Follow a fixed list of occurrence cuts, retaining the phase used in
each re-emission. The cut words are the literal prefixes at those indices. -/
noncomputable def runCuts (move : G →* G) (img : A → List A) (step : A → G) :
    List (List A × List A) → G → Chain A G → G × Chain A G
  | [], d, C => (d, C)
  | (u, v) :: rest, d, C =>
      runCuts move img step rest ((phase step u)⁻¹ * move d * phase step v)
        (twoSided step u v (move d) (subdivide move img step C))

/-- Quotienting the count phase before a fixed indexed continuation
gives exactly the same result as quotienting its output. -/
theorem project_runCuts [Fintype H] (q : G →* H)
    (move : G →* G) (moveQ : H →* H) (commutes : ∀ g, q (move g) = moveQ (q g))
    (img : A → List A) (step : A → G) (cuts : List (List A × List A))
    (d : G) (C : Chain A G) :
    let result := runCuts move img step cuts d C
    (q result.1, project q result.2) =
      runCuts moveQ img (q ∘ step) cuts (q d) (project q C) := by
  induction cuts generalizing d C with
  | nil => rfl
  | cons uv rest ih =>
    obtain ⟨u, v⟩ := uv
    simp only [runCuts]
    rw [ih, projected_step q move moveQ commutes, map_mul, map_mul, map_inv,
      phase_project, phase_project, commutes]

/-- An invisible change in the original phase and a change in the
chain killed by the same quotient remain invisible at every depth
when the indexed cuts are held fixed. -/
theorem projected_runCuts_intervention [Fintype H] (q : G →* H)
    (move : G →* G) (moveQ : H →* H) (commutes : ∀ g, q (move g) = moveQ (q g))
    (img : A → List A) (step : A → G) (cuts : List (List A × List A))
    (d k : G) (C C' : Chain A G) (hidden : q k = 1)
    (same : project q C' = project q C) :
    let original := runCuts move img step cuts d C
    let shifted := runCuts move img step cuts (d * k) C'
    (q shifted.1, project q shifted.2) = (q original.1, project q original.2) := by
  dsimp only
  rw [project_runCuts q move moveQ commutes, project_runCuts q move moveQ commutes,
    map_mul, hidden, mul_one, same]

/-- For fixed indexed cuts, a phase intervention is simply transported
by the original count action. The cut translations cancel from the phase
difference even when they inject a difference into the chain. -/
theorem runCuts_phase_shift {G : Type*} [CommGroup G] [Fintype G]
    (move : G →* G) (img : A → List A) (step : A → G)
    (cuts : List (List A × List A)) (d k : G) (C C' : Chain A G) :
    (runCuts move img step cuts (d * k) C').1 =
      (runCuts move img step cuts d C).1 * (move : G → G)^[cuts.length] k := by
  induction cuts generalizing d k C C' with
  | nil => rfl
  | cons uv rest ih =>
    obtain ⟨u, v⟩ := uv
    simp only [runCuts, map_mul, List.length_cons, Function.iterate_succ_apply]
    have hphase : (phase step u)⁻¹ * (move d * move k) * phase step v =
        ((phase step u)⁻¹ * move d * phase step v) * move k := by ac_rfl
    rw [hphase, ih]

end Words

section Characters

variable {A G K : Type*} [Group G] [Fintype G] [Fintype A]
  [Field K] [Algebra ℚ K]

/-- The letter-resolved evaluation of a rational chain at a residue character. -/
noncomputable def evaluate (χ : G →* K) : Chain A G →ₗ[ℚ] (A → K) := by
  classical
  exact ∑ i : G × A, (LinearMap.proj i).smulRight (Pi.single i.2 (χ i.1))

theorem evaluate_indicator [DecidableEq A] (χ : G →* K) (g : G) (a : A) :
    evaluate χ (indicator g a) = Pi.single a (χ g) := by
  classical
  simp only [evaluate, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
    indicator, Pi.single_apply, ite_smul, one_smul, zero_smul]
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
  funext b
  by_cases hb : b = a <;> simp [hb]

theorem evaluate_translate (χ : G →* K) (g : G) (C : Chain A G) :
    evaluate χ (translate g C) = χ g • evaluate χ C := by
  classical
  have he : (evaluate χ (A := A)).comp (translate g) = χ g • evaluate χ := by
    apply LinearMap.pi_ext
    intro i c
    obtain ⟨h,a⟩ := i
    rw [single_eq_smul_indicator h a c]
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, map_smul, translate_indicator,
      evaluate_indicator, map_mul]
    congr 1
    funext b
    by_cases hb : b = a <;> simp [hb]
  exact LinearMap.congr_fun he C

/-- Column `a` records the literal image word of `a` at the chosen character. -/
noncomputable def residueMatrix (χ : G →* K) (step : A → G) (img : A → List A) :
    Matrix A A K := fun b a => evaluate χ (wordChain step 1 (img a)) b

/-- Subdivision of arbitrary rational chains transports a character by
precomposition with the phase action and applies the literal word matrix. -/
theorem evaluate_subdivide (χ : G →* K) (move : G →* G) (img : A → List A)
    (step : A → G) (C : Chain A G) :
    evaluate χ (subdivide move img step C) =
      (residueMatrix χ step img).mulVec (evaluate (χ.comp move) C) := by
  classical
  have he : (evaluate χ).comp (subdivide move img step) =
      ((Matrix.toLin' (residueMatrix χ step img)).restrictScalars ℚ).comp
        (evaluate (χ.comp move)) := by
    apply LinearMap.pi_ext
    intro i c
    obtain ⟨g,a⟩ := i
    rw [single_eq_smul_indicator g a c]
    simp only [map_smul, LinearMap.comp_apply, subdivide_indicator, evaluate_indicator,
      MonoidHom.comp_apply]
    congr 1
    have hstart : wordChain step (move g) (img a) =
        translate (move g) (wordChain step 1 (img a)) := by
      rw [translate_wordChain, mul_one]
    rw [hstart, evaluate_translate]
    funext b
    simp [Matrix.mulVec, dotProduct, residueMatrix, Pi.single_apply, mul_comm]
  exact LinearMap.congr_fun he C

/-- Vary the grown relative count phase by `k`, holding both literal
cuts and the incoming chain fixed. This is the resulting change in the
reemitted chain, including its recutting phase. -/
theorem evaluate_phase_intervention (χ : G →* K) (step : A → G)
    (u v : List A) (d k : G) (C : Chain A G) :
    evaluate χ (twoSided step u v (d * k) C) - evaluate χ (twoSided step u v d C) =
      (χ ((phase step u)⁻¹ * d) * (χ k - 1)) • evaluate χ (wordChain step 1 v) := by
  funext a
  simp only [twoSided, evaluate_translate, map_mul, map_add, map_sub, Pi.sub_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- A hidden phase reaches the emitted chain precisely when the
character sees that phase and the minus prefix supplies a signal. -/
theorem evaluate_phase_inactive_iff (χ : G →* K) (step : A → G)
    (u v : List A) (d k : G) (C : Chain A G) :
    evaluate χ (twoSided step u v (d * k) C) = evaluate χ (twoSided step u v d C) ↔
      χ k = 1 ∨ evaluate χ (wordChain step 1 v) = 0 := by
  have hne (g : G) : χ g ≠ 0 := by
    intro hz
    have h := χ.map_mul g g⁻¹
    rw [mul_inv_cancel, map_one, hz, zero_mul] at h
    exact one_ne_zero h
  rw [← sub_eq_zero, evaluate_phase_intervention, smul_eq_zero,
    mul_eq_zero]
  simp [hne, sub_eq_zero]

/-- The mixed difference isolates coupling between a hidden phase and a
change of minus cut. This comparison removes the terms contributed by
the common incoming chain and plus cut. -/
theorem evaluate_mixed_cut_difference (χ : G →* K) (step : A → G)
    (u v v' : List A) (d k : G) (C : Chain A G) :
    (evaluate χ (twoSided step u v' (d * k) C) - evaluate χ (twoSided step u v' d C)) -
      (evaluate χ (twoSided step u v (d * k) C) - evaluate χ (twoSided step u v d C)) =
        (χ ((phase step u)⁻¹ * d) * (χ k - 1)) •
          (evaluate χ (wordChain step 1 v') - evaluate χ (wordChain step 1 v)) := by
  rw [evaluate_phase_intervention, evaluate_phase_intervention, smul_sub]

/-- The discrepancy along a fixed indexed move splits into transported
incoming discrepancy and fresh injection by the grown hidden phase. -/
theorem evaluate_step_difference (χ : G →* K)
    (move : G →* G) (img : A → List A) (step : A → G)
    (u v : List A) (d k : G) (C C' : Chain A G) :
    evaluate χ (twoSided step u v (move (d * k)) (subdivide move img step C')) -
      evaluate χ (twoSided step u v (move d) (subdivide move img step C)) =
      χ (phase step u)⁻¹ • (residueMatrix χ step img).mulVec
        (evaluate (χ.comp move) (C' - C)) +
      (χ ((phase step u)⁻¹ * move d) * (χ (move k) - 1)) •
        evaluate χ (wordChain step 1 v) := by
  funext a
  simp only [twoSided, evaluate_translate, map_mul, map_inv, map_add, map_sub,
    evaluate_subdivide, Matrix.mulVec_sub, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  ring

/-- At the first step where the two readings can separate, the incoming
term vanishes. A new separation then requires both an active grown phase
and a nonzero prefix signal at that character. -/
theorem evaluate_step_inactive_iff (χ : G →* K)
    (move : G →* G) (img : A → List A) (step : A → G)
    (u v : List A) (d k : G) (C C' : Chain A G)
    (same : evaluate (χ.comp move) C' = evaluate (χ.comp move) C) :
    evaluate χ (twoSided step u v (move (d * k)) (subdivide move img step C')) =
      evaluate χ (twoSided step u v (move d) (subdivide move img step C)) ↔
      χ (move k) = 1 ∨ evaluate χ (wordChain step 1 v) = 0 := by
  rw [← sub_eq_zero, evaluate_step_difference, map_sub, same, sub_self,
    Matrix.mulVec_zero, smul_zero, zero_add]
  rw [← evaluate_phase_intervention χ step u v (move d) (move k) (subdivide move img step C),
    sub_eq_zero, evaluate_phase_inactive_iff]

end Characters

end PisotSpec.Subst.RationalReturnChain
