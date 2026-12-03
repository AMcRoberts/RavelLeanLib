import Foundations.Substitutions.Dynamics.StaggeredReturnFamily
import Foundations.Substitutions.Dynamics.CutFreeBoundaryCharge
import Mathlib

/-! Exact native cut sewing. The finite child index is retained all the
way through gluing. The probability of a child is its measured mass
divided by the total mass at its parent cut. -/

namespace PisotSpec.LiteralCutGluing

open Matrix

variable {P E : Type*} [Fintype P] [Fintype E] [DecidableEq P]

/-- Isometric preparation of the indexed children from the parent
cut. Squaring an entry gives the actual conditional mass. -/
noncomputable def prepare (parent : E → P) (mass : E → ℝ) (total : P → ℝ) :
    Matrix E P ℝ :=
  fun e a => if parent e=a then Real.sqrt (mass e / total a) else 0

omit [Fintype P] in
/-- Closing the fine cut gives the identity on the prepared parent
states. Distinct indexed children are retained in the contraction. -/
theorem glue_prepared_is_identity (parent : E → P) (mass : E → ℝ)
    (total : P → ℝ) (nonnegative : ∀ e, 0 ≤ mass e)
    (positive : ∀ a, 0 < total a)
    (conserves : ∀ a, ∑ e ∈ Finset.univ.filter (fun e => parent e=a), mass e = total a) :
    (prepare parent mass total)ᵀ * prepare parent mass total = 1 := by
  classical
  ext a b
  rw [Matrix.mul_apply,Matrix.one_apply]
  by_cases equal : a=b
  · subst b
    rw [if_pos rfl]
    have term (e : E) :
        ((prepare parent mass total)ᵀ a e) * (prepare parent mass total e a) =
          if parent e=a then mass e/total a else 0 := by
      simp only [prepare,Matrix.transpose_apply]
      by_cases contains : parent e=a
      · rw [if_pos contains, if_pos contains,Real.mul_self_sqrt]
        exact div_nonneg (nonnegative e) (positive a).le
      · simp [contains]
    simp_rw [term]
    rw [Finset.sum_ite,Finset.sum_const_zero,add_zero,← Finset.sum_div,conserves,
      div_self (positive a).ne']
  · rw [if_neg equal]
    apply Finset.sum_eq_zero
    intro e _
    simp only [prepare,Matrix.transpose_apply]
    by_cases first : parent e=a
    · have second : parent e≠b := fun eq => equal (first.symm.trans eq)
      simp [second]
    · simp [first]

/-- Closing on the fine side gives the trace of the prepared
projection. The total is the number of parent slots. -/
theorem prepared_trace_eq_parent_count (parent : E → P) (mass : E → ℝ)
    (total : P → ℝ) (nonnegative : ∀ e, 0 ≤ mass e)
    (positive : ∀ a, 0 < total a)
    (conserves : ∀ a, ∑ e ∈ Finset.univ.filter (fun e => parent e=a), mass e = total a) :
    Matrix.trace (prepare parent mass total * (prepare parent mass total)ᵀ) =
      (Fintype.card P : ℝ) := by
  rw [Matrix.trace_mul_comm,
    glue_prepared_is_identity parent mass total nonnegative positive conserves]
  simp

/-- The legitimate edge family is the dependent list of every
indexed occurrence at each parent slot. Gluing their actual weights
reproduces the uncut parent preparation exactly. -/
theorem word_rows_sew {A B : Type*} (parents : List A) (image : A → List B)
    (weight : B → ℝ) (total : A → ℝ) (positive : ∀ a, 0 < total a)
    (nonnegative : ∀ b, 0 ≤ weight b)
    (mass : ∀ a, ((image a).map weight).sum = total a) :
    let E := Σ i : Fin parents.length, Fin (image (parents.get i)).length
    let p : E → Fin parents.length := Sigma.fst
    let mu : E → ℝ := fun e => weight ((image (parents.get e.1)).get e.2)
    let w : Fin parents.length → ℝ := fun i => total (parents.get i)
    (prepare p mu w)ᵀ * prepare p mu w = 1 ∧
      Matrix.trace (prepare p mu w * (prepare p mu w)ᵀ) = (parents.length : ℝ) := by
  classical
  dsimp only
  let E := Σ i : Fin parents.length, Fin (image (parents.get i)).length
  let f : E → ℝ := fun e => weight ((image (parents.get e.1)).get e.2)
  have byParent (i : Fin parents.length) :
      ∑ e ∈ Finset.univ.filter (fun e : E => e.1=i), f e = total (parents.get i) := by
    rw [Finset.sum_filter,Fintype.sum_sigma]
    simp only [f]
    rw [Finset.sum_eq_single i]
    · rw [← List.sum_ofFn]
      simpa [List.ofFn_getElem_eq_map,List.get_eq_getElem] using mass (parents.get i)
    · intro b _ ne
      simp [ne]
    · simp
  refine ⟨glue_prepared_is_identity Sigma.fst f _ (fun _ => nonnegative _) (fun _ => positive _) byParent,?_⟩
  let C := prepare (E := E) Sigma.fst f (fun i => total (parents.get i))
  change Matrix.trace (C*Cᵀ)=(parents.length : ℝ)
  have checked : Matrix.trace (C*Cᵀ)=(Fintype.card (Fin parents.length) : ℝ) :=
    prepared_trace_eq_parent_count Sigma.fst f _ (fun _ => nonnegative _) (fun _ => positive _) byParent
  simpa only [Fintype.card_fin] using checked

/-- The indexed overlap sweep supplies the mass in the sewing
calculation. No source word or occurrence slot is identified with
another having the same labels and offset. -/
theorem native_sweep_sews {n : ℕ} (sigma : PisotSpec.Subst n) {beta : ℝ} {ell : Fin n → ℝ}
    (lengths : sigma.LengthVec beta ell) (hb : 0 < beta)
    {T : Finset (PisotSpec.Subst.Overlap n)} (trap : sigma.IsTrapSet beta ell T)
    (parents : List T) :
    let W := sigma.trapWord lengths hb T
      (fun o ho => ⟨trap.overlap o ho,trap.noncoin o ho⟩) trap.closed
    let E := Σ i : Fin parents.length, Fin (W.img (parents.get i)).length
    let p : E → Fin parents.length := Sigma.fst
    let mu : E → ℝ := fun e => PisotSpec.Subst.ovLen ell
      ((W.img (parents.get e.1)).get e.2).val
    let w : Fin parents.length → ℝ := fun i => beta*PisotSpec.Subst.ovLen ell (parents.get i).val
    (prepare p mu w)ᵀ * prepare p mu w = 1 ∧
      Matrix.trace (prepare p mu w * (prepare p mu w)ᵀ) = (parents.length : ℝ) := by
  let obs := fun o ho => And.intro (trap.overlap o ho) (trap.noncoin o ho)
  let W := sigma.trapWord lengths hb T obs trap.closed
  let weight (a : T) := PisotSpec.Subst.ovLen ell a.val
  have positive (a : T) : 0 < weight a :=
    PisotSpec.Subst.ovLen_pos lengths.1 (trap.overlap a.val a.property)
  have mass (a : T) : ((W.img a).map weight).sum = beta*weight a := by
    have placed := sigma.trapImg_val lengths hb T obs trap.closed a
    change (W.img a).map Subtype.val = _ at placed
    calc
      _ = (((W.img a).map Subtype.val).map (PisotSpec.Subst.ovLen ell)).sum := by
        rw [List.map_map]
        rfl
      _ = _ := by rw [placed,PisotSpec.Subst.trapSub_len lengths hb (trap.overlap a.val a.property)]
  exact word_rows_sew parents W.img weight (fun a => beta*weight a)
    (fun a => mul_pos hb (positive a)) (fun a => (positive a).le) mass

/-- Moving a cut across two consecutive preparation maps preserves
the trace of the same prepared exterior space. The newly exposed
fine basis vectors are counted only through the prepared projection. -/
theorem composite_preparation_trace {Q : Type*} [Fintype Q] [DecidableEq E]
    [DecidableEq Q] (V : Matrix E P ℝ) (W : Matrix Q E ℝ)
    (first : Vᵀ*V=1) (second : Wᵀ*W=1) :
    ((W*V)ᵀ*(W*V) = 1) ∧ Matrix.trace ((W*V)*(W*V)ᵀ)=(Fintype.card P : ℝ) := by
  have composed : (W*V)ᵀ*(W*V)=1 := by
    rw [Matrix.transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Wᵀ W V,
      second,Matrix.one_mul,first]
  exact ⟨composed,by rw [Matrix.trace_mul_comm,composed]; simp⟩

/-- An elementary lower trace weight is what turns finite gluing
amplitude into a bound on the number of retained histories. -/
theorem glued_size_of_weight_floor {I : Type*} [Fintype I]
    (weight : I → ℝ) (floor budget : ℝ)
    (floorPositive : 0 < floor) (weightFloor : ∀ i, floor ≤ weight i)
    (gluedBound : ∑ i, weight i ≤ budget) :
    (Fintype.card I : ℝ) ≤ budget/floor := by
  apply (le_div_iff₀ floorPositive).mpr
  calc
    _ = ∑ _i : I, floor := by simp
    _ ≤ ∑ i, weight i := Finset.sum_le_sum fun i _ => weightFloor i
    _ ≤ _ := gluedBound

/-- For actual refinement history weights, an expanding total mass
precludes a positive weight floor shared by all refinement depths. -/
theorem refinement_weights_no_uniform_floor (beta W B : ℝ) (expands : 1 < beta)
    (positive : 0 < W) (floor : ℝ) (floorPositive : 0 < floor) :
    ∃ depth : ℕ, ∀ width : ℝ, width ≤ B →
      width/(beta^depth*W) < floor := by
  obtain ⟨k,large⟩ := pow_unbounded_of_one_lt (B/(floor*W)) expands
  have grows := (div_lt_iff₀ (mul_pos floorPositive positive)).mp large
  refine ⟨k,fun width bounded => (div_lt_iff₀ (mul_pos
    (pow_pos (zero_lt_one.trans expands) _) positive)).mpr ?_⟩
  apply bounded.trans_lt
  calc
    B < beta^k*(floor*W) := grows
    _ = floor*(beta^k*W) := by ring

/-- The conditional masses of the original indexed native
histories have no common positive floor. The entire cut population
is retained, while total mass follows the exact inflation law. -/
theorem native_history_weight_floor_fails {n : ℕ} (sigma : PisotSpec.Subst n)
    {beta : ℝ} {ell : Fin n → ℝ} (expands : 1 < beta)
    (lengths : sigma.LengthVec beta ell) {T : Finset (PisotSpec.Subst.Overlap n)}
    (trap : sigma.IsTrapSet beta ell T) (seed : T) (floor : ℝ) (floorPositive : 0 < floor) :
    let W := sigma.trapWord lengths (zero_lt_one.trans expands) T
      (fun o ho => ⟨trap.overlap o ho,trap.noncoin o ho⟩) trap.closed
    let width (t : T) := PisotSpec.Subst.ovLen ell t.val
    ∃ depth : ℕ, ∀ cell ∈ StaggeredReturnFamily.wordIter W.img depth seed,
      width cell / (((StaggeredReturnFamily.wordIter W.img depth seed).map width).sum) < floor := by
  dsimp only
  let obs := fun o ho => And.intro (trap.overlap o ho) (trap.noncoin o ho)
  let hb := zero_lt_one.trans expands
  let W := sigma.trapWord lengths hb T obs trap.closed
  let width (t : T) := PisotSpec.Subst.ovLen ell t.val
  let roof := ∑ a : Fin n, ell a
  have weight (a : T) : 0 < width a :=
    PisotSpec.Subst.ovLen_pos lengths.1 (trap.overlap a.val a.property)
  have oneStep (a : T) : ((W.img a).map width).sum = beta*width a := by
    have placed := sigma.trapImg_val lengths hb T obs trap.closed a
    change (W.img a).map Subtype.val = _ at placed
    calc
      _ = (((W.img a).map Subtype.val).map (PisotSpec.Subst.ovLen ell)).sum := by
        rw [List.map_map]
        rfl
      _ = _ := by rw [placed,PisotSpec.Subst.trapSub_len lengths hb (trap.overlap a.val a.property)]
  have expand (xs : List T) : (((xs.flatMap W.img).map width).sum) = beta*(xs.map width).sum := by
    induction xs with
    | nil => simp
    | cons a rest ih =>
      simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons]
      rw [oneStep,ih,mul_add]
  have total (m : ℕ) :
      ((StaggeredReturnFamily.wordIter W.img m seed).map width).sum=beta^m*width seed := by
    induction m with
    | zero => simp [StaggeredReturnFamily.wordIter]
    | succ m ih =>
      rw [StaggeredReturnFamily.wordIter,expand,ih,pow_succ',mul_assoc]
  obtain ⟨m,small⟩ :=
    refinement_weights_no_uniform_floor beta (width seed) roof expands (weight seed) floor floorPositive
  refine ⟨m,?_⟩
  intro cell _
  change width cell / (((StaggeredReturnFamily.wordIter W.img m seed).map width).sum) < floor
  rw [total]
  apply small
  apply le_trans _ (Finset.single_le_sum (fun b _ => (lengths.1 b).le)
    (Finset.mem_univ cell.val.1))
  unfold width PisotSpec.Subst.ovLen
  exact sub_le_self _ (le_max_left _ _) |>.trans (min_le_left _ _)

/-- A phase boost defined solely by the common boundary value. -/
def boosted {I B : Type*} (boundary : I → B) (phase : B → ℂˣ)
    (A : Matrix I I ℂ) : Matrix I I ℂ :=
  fun i j => (phase (boundary i) : ℂ)*A i j*((phase (boundary j))⁻¹ : ℂˣ)

/-- A relative boost produces no response on operators supported on
one boundary band at a time. This is an exact scalar-band case of
the gluing comparison. -/
theorem boundary_supported_boost_eq {I B : Type*}
    (boundary : I → B) (phase : B → ℂˣ) (A : Matrix I I ℂ)
    (support : ∀ i j, boundary i≠boundary j → A i j=0) :
    boosted boundary phase A = A := by
  ext i j
  unfold boosted
  by_cases same : boundary i=boundary j
  · rw [same]
    calc
      _ = A i j * ((phase (boundary j) : ℂ)*((phase (boundary j))⁻¹ : ℂˣ)) := by ring
      _ = _ := by simp
  · simp [support i j same]

/-- Cut-independence of a diagonal charge forces it to be inherited
on every positive child. A charge that distinguishes those children
cannot be carried through the same sewing map as an inherited charge. -/
theorem prepared_diagonal_intertwines_iff [DecidableEq E]
    (parent : E → P) (mass : E → ℝ) (total : P → ℝ)
    (positiveMass : ∀ e, 0 < mass e) (positiveTotal : ∀ a, 0 < total a)
    (fine : E → ℝ) (coarse : P → ℝ) :
    Matrix.diagonal fine * prepare parent mass total =
      prepare parent mass total * Matrix.diagonal coarse ↔
      ∀ e, fine e = coarse (parent e) := by
  constructor
  · intro compatible e
    have entry := congrArg (fun A : Matrix E P ℝ => A e (parent e)) compatible
    rw [Matrix.diagonal_mul,Matrix.mul_diagonal] at entry
    have amplitude : prepare parent mass total e (parent e) ≠ 0 := by
      have h := (Real.sqrt_pos.mpr (div_pos (positiveMass e) (positiveTotal (parent e)))).ne'
      simpa [prepare] using h
    apply mul_right_cancel₀ amplitude
    exact entry.trans (mul_comm _ _)
  · intro inherited
    ext e p
    rw [Matrix.diagonal_mul,Matrix.mul_diagonal]
    by_cases hits : parent e=p
    · rw [inherited e,hits,mul_comm]
    · simp [prepare,hits]

/-- The common prepared space of two cut charts. The local
normalizers can be absorbed into the two freely chosen coefficient
functions, leaving the same positive mass factor on each edge. -/
def jointlyPrepared {I L R : Type*} (left : I → L) (right : I → R)
    (weight v : I → ℝ) : Prop :=
  (∃ a : L → ℝ, ∀ i, v i=weight i*a (left i)) ∧
  (∃ b : R → ℝ, ∀ i, v i=weight i*b (right i))

/-- When the actual overlap graph is connected, the common
prepared space is one-dimensional. This rank concerns the gluing
of the two charts, even when their cuts are all distinct. -/
theorem common_prepared_space_on_connected_cut {I L R : Type*} [Nonempty I]
    (left : I → L) (right : I → R) (weight : I → ℝ) (positive : ∀ i, 0<weight i)
    (connected : ∀ i j : I, Relation.ReflTransGen
      (fun a b => left a=left b ∨ right a=right b) i j)
    (v : I → ℝ) :
    jointlyPrepared left right weight v ↔ ∃ c : ℝ, ∀ i, v i=weight i*c := by
  classical
  constructor
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    let origin : I := Classical.choice inferInstance
    have ratioA (i : I) : v i/weight i = a (left i) := by
      rw [ha i,mul_comm,mul_div_cancel_right₀ _ (positive i).ne']
    have ratioB (i : I) : v i/weight i = b (right i) := by
      rw [hb i,mul_comm,mul_div_cancel_right₀ _ (positive i).ne']
    have across {i j : I}
        (walk : Relation.ReflTransGen (fun a b => left a=left b ∨ right a=right b) i j) :
        v i/weight i=v j/weight j := by
      induction walk with
      | refl => rfl
      | @tail u t route step ih =>
        apply ih.trans
        rcases step with same | same
        · rw [ratioA u,ratioA t,same]
        · rw [ratioB u,ratioB t,same]
    refine ⟨v origin/weight origin,?_⟩
    intro i
    have h := across (connected i origin)
    calc
      v i = weight i * (v i/weight i) := by rw [mul_comm,div_mul_cancel₀ _ (positive i).ne']
      _ = _ := by rw [h]
  · rintro ⟨c,h⟩
    exact ⟨⟨fun _ => c,h⟩,⟨fun _ => c,h⟩⟩

/-- An insertion preserving both prepared charts acts by a scalar on
their common prepared vector. This also applies to insertions mixing
different occurrence indices. -/
theorem common_vector_scalar_of_chart_preservation {I L R : Type*} [Nonempty I]
    (left : I → L) (right : I → R) (weight : I → ℝ)
    (positive : ∀ i, 0 < weight i)
    (connected : ∀ i j : I, Relation.ReflTransGen
      (fun a b => left a = left b ∨ right a = right b) i j)
    (insert : (I → ℝ) → (I → ℝ))
    (preservesLeft : ∀ v, (∃ a : L → ℝ, ∀ i, v i = weight i * a (left i)) →
      ∃ a : L → ℝ, ∀ i, insert v i = weight i * a (left i))
    (preservesRight : ∀ v, (∃ b : R → ℝ, ∀ i, v i = weight i * b (right i)) →
      ∃ b : R → ℝ, ∀ i, insert v i = weight i * b (right i)) :
    ∃ c : ℝ, ∀ i, insert weight i = weight i * c :=
  (common_prepared_space_on_connected_cut left right weight positive connected _).mp
    ⟨preservesLeft weight ⟨fun _ => 1, fun i => (mul_one (weight i)).symm⟩,
     preservesRight weight ⟨fun _ => 1, fun i => (mul_one (weight i)).symm⟩⟩

section Response

variable {I : Type*} [Fintype I]

/-- The return probability for a normalized prepared row after a
relative phase insertion, read by projecting onto that same row. -/
noncomputable def preparedResponse (weight phase : I → ℝ) : ℝ :=
  (∑ i, weight i*Real.cos (phase i))^2 + (∑ i, weight i*Real.sin (phase i))^2

theorem preparedResponse_pairwise (weight phase : I → ℝ) :
    preparedResponse weight phase =
      ∑ i, ∑ j, weight i*weight j*Real.cos (phase i-phase j) := by
  have square (f : I → ℝ) : (∑ i,f i)^2 = ∑ i,∑ j,f i*f j := by
    rw [pow_two,Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  unfold preparedResponse
  rw [square,square,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [Real.cos_sub]
  ring

/-- A native row with two distinct visible phases has a strict
response. This can occur before any of its child cuts align. -/
theorem preparedResponse_lt_of_two_phases (weight phase : I → ℝ)
    (nonnegative : ∀ i, 0 ≤ weight i)
    (normalized : ∑ i, weight i=1) (a b : I)
    (left : 0 < weight a) (right : 0 < weight b)
    (small : -(2*Real.pi) < phase a-phase b)
    (large : phase a-phase b < 2*Real.pi)
    (different : phase a-phase b ≠ 0) :
    preparedResponse weight phase < 1 := by
  have comparison (i j : I) :
      weight i*weight j*Real.cos (phase i-phase j) ≤ weight i*weight j := by
    have h := mul_le_mul_of_nonneg_left (Real.cos_le_one (phase i-phase j))
      (mul_nonneg (nonnegative i) (nonnegative j))
    simpa using h
  have strict : Real.cos (phase a-phase b) < 1 := by
    refine lt_of_le_of_ne (Real.cos_le_one _) ?_
    exact fun e => different ((Real.cos_eq_one_iff_of_lt_of_lt small large).mp e)
  rw [preparedResponse_pairwise]
  have total : (∑ i,∑ j,weight i*weight j)=1 := by
    simp_rw [← Finset.mul_sum,normalized,mul_one]
    exact normalized
  rw [← total]
  apply Finset.sum_lt_sum
  · exact fun i _ => Finset.sum_le_sum (fun j _ => comparison i j)
  · refine ⟨a,Finset.mem_univ _,?_⟩
    apply Finset.sum_lt_sum
    · exact fun j _ => comparison a j
    · refine ⟨b,Finset.mem_univ _,?_⟩
      simpa using mul_lt_mul_of_pos_left strict (mul_pos left right)

/-- Direct phase-concentration bound for the prepared native
overlap. The return-probability loss is controlled by the quadratic
spread of the phases of the same cut states. -/
theorem preparedResponse_loss_le_quadratic_spread (weight phase : I → ℝ)
    (nonnegative : ∀ i, 0 ≤ weight i) (normalized : ∑ i, weight i=1) :
    1-preparedResponse weight phase ≤
      ∑ i, ∑ j, weight i*weight j*((phase i-phase j)^2/2) := by
  rw [preparedResponse_pairwise]
  have ones : (∑ i,∑ j,weight i*weight j)=1 := by
    simp_rw [← Finset.mul_sum,normalized,mul_one]
    exact normalized
  rw [← ones,← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro j _
  have cosine := Real.one_sub_sq_div_two_le_cos (x := phase i-phase j)
  have localBound : 1-Real.cos (phase i-phase j) ≤ (phase i-phase j)^2/2 := by linarith
  have weighted := mul_le_mul_of_nonneg_left localBound
    (mul_nonneg (nonnegative i) (nonnegative j))
  rwa [mul_sub,mul_one] at weighted

/-- In particular a common narrow phase band suppresses the same
response on both sides of the exact native sewing calculation. -/
theorem preparedResponse_loss_le_band (weight phase : I → ℝ)
    (nonnegative : ∀ i, 0 ≤ weight i) (normalized : ∑ i, weight i=1)
    (center radius : ℝ) (radius_nonnegative : 0 ≤ radius)
    (inside : ∀ i, |phase i-center|≤radius) :
    1-preparedResponse weight phase ≤ 2*radius^2 := by
  apply (preparedResponse_loss_le_quadratic_spread weight phase nonnegative normalized).trans
  have pointwise (i j : I) : (phase i-phase j)^2/2 ≤ 2*radius^2 := by
    have a := abs_le.mp (inside i)
    have b := abs_le.mp (inside j)
    have bound : |phase i-phase j| ≤ 2*radius :=
      abs_le.mpr ⟨by linarith [a.1,b.2],by linarith [a.2,b.1]⟩
    have product := mul_le_mul bound bound (abs_nonneg _) (by linarith)
    rw [← abs_mul,abs_of_nonneg (mul_self_nonneg _)] at product
    nlinarith
  calc
    _ ≤ ∑ i,∑ j,weight i*weight j*(2*radius^2) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_left (pointwise i j) (mul_nonneg (nonnegative i) (nonnegative j))
    _ = (∑ i,∑ j,weight i*weight j)*(2*radius^2) := by
      simp_rw [Finset.sum_mul]
    _ = _ := by
      have ones : (∑ i,∑ j,weight i*weight j)=1 := by
        simp_rw [← Finset.mul_sum,normalized,mul_one]
        exact normalized
      rw [ones,one_mul]

/-- The phase insertion is observable as soon as two positively
weighted native children have different measured charges. -/
theorem preparedResponse_has_visible_phase (weight charge : I → ℝ)
    (nonnegative : ∀ i, 0 ≤ weight i) (normalized : ∑ i, weight i=1)
    (a b : I) (left : 0 < weight a) (right : 0 < weight b)
    (separate : charge a ≠ charge b) :
    ∃ eta : ℝ, 0 < eta ∧ preparedResponse weight (fun i => charge i/eta) < 1 := by
  let eta := 1+|charge a-charge b|
  have pos : 0 < eta := by dsimp [eta]; positivity
  have nonzero : charge a-charge b ≠ 0 := sub_ne_zero.mpr separate
  have diff : charge a/eta-charge b/eta = (charge a-charge b)/eta := (sub_div _ _ _).symm
  have short : |charge a/eta-charge b/eta| < 1 := by
    rw [diff,abs_div,abs_of_pos pos]
    apply (div_lt_iff₀ pos).mpr
    dsimp [eta]
    linarith
  have edges := abs_lt.mp short
  have pi := Real.pi_gt_three
  exact ⟨eta,pos,preparedResponse_lt_of_two_phases weight (fun i => charge i/eta)
    nonnegative normalized a b left right (by linarith [edges.1]) (by linarith [edges.2])
    (by rw [diff]; exact div_ne_zero nonzero pos.ne')⟩

end Response

section OwnerMass

open StaggeredReturnFamily (wordIter wordIter_add)
open scoped InnerProductSpace

/-- The mass of a class in an ordered word counts every occurrence. -/
noncomputable def classMass {A : Type*} (w : List A) (weight : A → ℝ)
    (inside : A → Prop) : ℝ := by
  classical
  exact (w.map fun a => if inside a then weight a else 0).sum

private theorem classMass_flatMap {A : Type*} (w : List A) (F : A → List A)
    (weight : A → ℝ) (inside : A → Prop) :
    classMass (w.flatMap F) weight inside =
      (w.map fun a => classMass (F a) weight inside).sum := by
  induction w with
  | nil => simp [classMass]
  | cons a w ih =>
    simp only [List.flatMap_cons, classMass, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]

private theorem word_mass {A : Type*} (F : A → List A) (weight : A → ℝ) (beta : ℝ)
    (one : ∀ a, ((F a).map weight).sum = beta * weight a) (k : ℕ) (a : A) :
    ((wordIter F k a).map weight).sum = beta^k * weight a := by
  have sweep (w : List A) : (((w.flatMap F).map weight).sum) = beta*(w.map weight).sum := by
    induction w with
    | nil => simp
    | cons a w ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
        List.sum_cons, one, ih, mul_add]
  induction k with
  | zero => simp [wordIter]
  | succ k ih => rw [wordIter, sweep, ih, pow_succ', mul_assoc]

private theorem classMass_ge_of_mem {A : Type*} (w : List A) (weight : A → ℝ)
    (positive : ∀ a, 0 ≤ weight a) (inside : A → Prop)
    {a : A} (seen : a ∈ w) (ha : inside a) :
    weight a ≤ classMass w weight inside := by
  classical
  have nonnegative (u : List A) : 0 ≤ classMass u weight inside :=
    List.sum_nonneg fun x hx => by
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx
      split <;> simp_all
  obtain ⟨left, right, rfl⟩ := List.append_of_mem seen
  have l := nonnegative left
  have r := nonnegative right
  simp only [classMass, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
    if_pos ha] at l r ⊢
  linarith

/-- Once every row has a fixed-depth occurrence of each owner, owner
mass is uniformly positive through all further cut changes. -/
theorem owner_class_mass_floor {A : Type*} (F : A → List A) (weight : A → ℝ)
    (beta m B : ℝ) (hb : 0 < beta) (hm : 0 < m) (hB : 0 < B)
    (lower : ∀ a, m ≤ weight a) (upper : ∀ a, weight a ≤ B)
    (one : ∀ a, ((F a).map weight).sum = beta * weight a)
    (inside : A → Prop) (radius : ℕ)
    (seen : ∀ a, ∃ b ∈ wordIter F radius a, inside b)
    (a : A) (k : ℕ) :
    (m / (B * beta^radius)) * (beta^(k+radius) * weight a) ≤
      classMass (wordIter F (k+radius) a) weight inside := by
  have row (b : A) : m ≤ classMass (wordIter F radius b) weight inside := by
    obtain ⟨c, hc, hi⟩ := seen b
    exact (lower c).trans
      (classMass_ge_of_mem _ weight (fun d => hm.le.trans (lower d)) inside hc hi)
  have scaled (b : A) : (m / B)*weight b ≤ m := by
    calc
      (m / B)*weight b ≤ (m / B)*B :=
        mul_le_mul_of_nonneg_left (upper b) (div_nonneg hm.le hB.le)
      _ = m := div_mul_cancel₀ _ hB.ne'
  have sumBound (w : List A) :
      (m/B)*(w.map weight).sum ≤
        (w.map fun b => classMass (wordIter F radius b) weight inside).sum := by
    induction w with
    | nil => simp
    | cons b w ih =>
      simp only [List.map_cons, List.sum_cons, mul_add]
      exact add_le_add ((scaled b).trans (row b)) ih
  rw [wordIter_add, classMass_flatMap]
  have bound := sumBound (wordIter F k a)
  rw [word_mass F weight beta one] at bound
  convert bound using 1
  rw [pow_add]
  have hr : beta^radius ≠ 0 := (pow_pos hb _).ne'
  field_simp

private theorem common_depth_for_two_classes {A : Type*} [Fintype A]
    (F : A → List A) (inside : A → Prop)
    (strong : ∀ a b, ∃ k, b ∈ wordIter F k a)
    (b c : A) (ib : inside b) (oc : ¬ inside c)
    (keep : ∀ a, ∃ d ∈ F a, (inside d ↔ inside a)) :
    ∃ R, ∀ a, (∃ d ∈ wordIter F R a, inside d) ∧
      (∃ d ∈ wordIter F R a, ¬ inside d) := by
  classical
  have extend (a : A) (k : ℕ) : ∃ d ∈ wordIter F k a, (inside d ↔ inside a) := by
    induction k with
    | zero => exact ⟨a, by simp [wordIter], Iff.rfl⟩
    | succ k ih =>
      obtain ⟨b, h, hb⟩ := ih
      obtain ⟨d, hd, hi⟩ := keep b
      exact ⟨d, List.mem_flatMap.mpr ⟨b, h, hd⟩, hi.trans hb⟩
  let l (a : A) := (strong a b).choose
  let r (a : A) := (strong a c).choose
  let R : ℕ := Finset.univ.sup fun a => max (l a) (r a)
  refine ⟨R, fun a => ?_⟩
  have h (d : ℕ) (hd : d ≤ R) {x : A} (hx : x ∈ wordIter F d a) :
      ∃ y ∈ wordIter F R a, (inside y ↔ inside x) := by
    obtain ⟨y, hy, same⟩ := extend x (R-d)
    refine ⟨y, ?_, same⟩
    rw [← Nat.add_sub_of_le hd, wordIter_add]
    exact List.mem_flatMap.mpr ⟨x, hx, hy⟩
  have aBound : max (l a) (r a) ≤ R :=
    Finset.le_sup (f := fun a => max (l a) (r a)) (Finset.mem_univ a)
  obtain ⟨d, hd, dl⟩ := h _ ((le_max_left _ _).trans aBound) (strong a b).choose_spec
  obtain ⟨e, he, er⟩ := h _ ((le_max_right _ _).trans aBound) (strong a c).choose_spec
  exact ⟨⟨d, hd, dl.mpr ib⟩, ⟨e, he, fun hs => oc (er.mp hs)⟩⟩

/-- The signed boost on a two-owner distribution has exact return
loss four times the product of the two owner masses. -/
theorem owner_phase_uniform_loss (p q δ : ℝ) (total : p + q = 1)
    (floorPositive : 0 < δ) (plusFloor : δ ≤ p) (minusFloor : δ ≤ q) :
    0 < 4*δ^2 ∧ 4*δ^2 ≤ 1-(p-q)^2 := by
  have product : δ*δ ≤ p*q :=
    mul_le_mul plusFloor minusFloor floorPositive.le (floorPositive.le.trans plusFloor)
  constructor
  · positivity
  · calc
      4*δ^2 ≤ 4*(p*q) := by nlinarith only [product]
      _ = 1-(p-q)^2 := by
        have sq := congrArg (fun x : ℝ => x^2) total
        nlinarith only [sq]

/-- In squared norm, even the best coarse coefficient loses the
phase variance. The same lower bound applies to an arbitrary coarse
output vector, row by row, because prepared rows have disjoint support. -/
theorem owner_phase_coarse_error (p q z : ℝ) (total : p+q = 1) :
    p*(1-z)^2+q*(-1-z)^2 = 1-(p-q)^2+(z-(p-q))^2 := by
  linear_combination (1+z^2)*(total)

/-- A norm-preserving insertion reading the sharp owner sign on every
indexed occurrence has no off-diagonal entries to adjust at the cut. -/
theorem owner_sign_determines_insertion {A : Type*} [Fintype A] [DecidableEq A]
    (U : Matrix A A ℝ) (sign : A → ℝ) (sharp : ∀ a, (sign a)^2 = 1)
    (reads : ∀ a, U a a = sign a) (preservesNorm : Uᵀ * U = 1) :
    U = Matrix.diagonal sign := by
  ext i j
  by_cases h : i = j
  · subst j
    simpa using reads i
  · have col : (∑ a, (U a j)^2) = 1 := by
      have entry := congrArg (fun M : Matrix A A ℝ => M j j) preservesNorm
      simpa [Matrix.mul_apply, pow_two] using entry
    have tailZero : (∑ a ∈ Finset.univ.erase j, (U a j)^2) = 0 := by
      have split := Finset.sum_erase_add Finset.univ (fun a => (U a j)^2) (Finset.mem_univ j)
      rw [col, reads j, sharp j] at split
      linarith
    have tiny := Finset.single_le_sum (f := fun a => (U a j)^2)
      (fun a _ => sq_nonneg (U a j)) (Finset.mem_erase.mpr ⟨h,Finset.mem_univ i⟩)
    rw [tailZero] at tiny
    have zero : U i j = 0 := by
      have sqZero := le_antisymm tiny (sq_nonneg (U i j))
      by_contra nonzero
      exact pow_ne_zero 2 nonzero sqZero
    simpa [h] using zero

/-- Allowing occurrence mixing cannot make an exact owner measurement
compatible with the original sewing when a parent has both owners. -/
theorem sharp_owner_intertwines_iff [DecidableEq E]
    (parent : E → P) (mass : E → ℝ) (total : P → ℝ)
    (positiveMass : ∀ e, 0 < mass e) (positiveTotal : ∀ a, 0 < total a)
    (U : Matrix E E ℝ) (fine : E → ℝ) (coarse : P → ℝ)
    (sharp : ∀ e, (fine e)^2 = 1) (reads : ∀ e, U e e = fine e)
    (preservesNorm : Uᵀ * U = 1) :
    U * prepare parent mass total = prepare parent mass total * Matrix.diagonal coarse ↔
      ∀ e, fine e = coarse (parent e) := by
  rw [owner_sign_determines_insertion U fine sharp reads preservesNorm]
  exact prepared_diagonal_intertwines_iff parent mass total positiveMass positiveTotal fine coarse

/-- The orthogonal component provides the exact second state needed
to retain a sharp flip under compression. The result determines its
weight and how the flip acts on both states. -/
theorem flip_orthogonal_component {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (D : H →ₗ[ℝ] H) (involution : ∀ x, D (D x) = x)
    (isometry : ∀ x y, ⟪D x, D y⟫_ℝ = ⟪x, y⟫_ℝ)
    (v : H) (unit : ⟪v, v⟫_ℝ = 1) :
    let m := ⟪v, D v⟫_ℝ
    let residual := D v - m • v
    ⟪v, residual⟫_ℝ = 0 ∧ ⟪residual, residual⟫_ℝ = 1-m^2 ∧
      D residual = (1-m^2) • v - m • residual := by
  dsimp only
  let m := ⟪v, D v⟫_ℝ
  change ⟪v, D v - m • v⟫_ℝ = 0 ∧
    ⟪D v - m • v, D v - m • v⟫_ℝ = 1-m^2 ∧
    D (D v - m • v) = (1-m^2) • v - m • (D v - m • v)
  have reverse : ⟪D v, v⟫_ℝ = m := real_inner_comm v (D v)
  have dd : ⟪D v, D v⟫_ℝ = 1 := (isometry v v).trans unit
  refine ⟨?_, ?_, ?_⟩
  · rw [inner_sub_right, real_inner_smul_right, unit]
    change m - m*1 = 0
    ring
  · simp only [inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, reverse, dd, unit]
    change 1 - m*m - (m*m - m*(m*1)) = 1-m^2
    ring
  · rw [map_sub, map_smul, involution, smul_sub, smul_smul, sub_sub_eq_add_sub,
      ← add_smul]
    have coeff : (1-m^2) + m*m = 1 := by ring
    rw [coeff, one_smul]

/-- For a recurrent seam-free native sweep, the relative phase which
flips one boundary owner keeps a uniform return loss at every deep cut.
Both masses use the complete literal descendant list. -/
theorem native_owner_phase_loss {n : ℕ} (sigma : PisotSpec.Subst n)
    {beta : ℝ} {ell : Fin n → ℝ} (expands : 1 < beta)
    (lengths : sigma.LengthVec beta ell) {T : Finset (PisotSpec.Subst.Overlap n)}
    (trap : sigma.IsTrapSet beta ell T) (seed : T)
    (connected : ∀ a ∈ T, ∀ b ∈ T, Relation.ReflTransGen (sigma.IsChild beta ell) a b)
    (noSeam : ∀ a ∈ T, a.2.2 ≠ 0) :
    let W := sigma.trapWord lengths (zero_lt_one.trans expands) T
      (fun o ho => ⟨trap.overlap o ho,trap.noncoin o ho⟩) trap.closed
    let weight (a : T) := PisotSpec.Subst.ovLen ell a.val
    let owns (a : T) := a.val.2.2 < 0
    ∃ R : ℕ, ∃ gap : ℝ, 0 < gap ∧ ∀ a : T, ∀ k : ℕ,
      let w := wordIter W.img (k+R) a
      let total := beta^(k+R)*weight a
      let plus := classMass w weight owns / total
      let minus := classMass w weight (fun b => ¬ owns b) / total
      plus + minus = 1 ∧ gap ≤ 1-(plus-minus)^2 ∧
        ∀ z : ℝ, gap ≤ plus*(1-z)^2+minus*(-1-z)^2 := by
  classical
  dsimp only
  let hb := zero_lt_one.trans expands
  let obs := fun o ho => And.intro (trap.overlap o ho) (trap.noncoin o ho)
  let W := sigma.trapWord lengths hb T obs trap.closed
  let weight (a : T) := PisotSpec.Subst.ovLen ell a.val
  let owns (a : T) := a.val.2.2 < 0
  have positive (a : T) : 0 < weight a :=
    PisotSpec.Subst.ovLen_pos lengths.1 (trap.overlap _ a.property)
  have one (a : T) : ((W.img a).map weight).sum = beta*weight a := by
    have eq := sigma.trapImg_val lengths hb T obs trap.closed a
    change (W.img a).map Subtype.val = _ at eq
    calc
      _ = (((W.img a).map Subtype.val).map (PisotSpec.Subst.ovLen ell)).sum := by
        rw [List.map_map]
        rfl
      _ = _ := by rw [eq, PisotSpec.Subst.trapSub_len lengths hb (trap.overlap _ a.property)]
  have covers {a b : T} (edge : sigma.IsChild beta ell a.val b.val) : b ∈ W.img a := by
    have walked := StaggeredReturnFamily.complete_sweep_of_legal_child sigma lengths hb
      (trap.overlap a.val a.property) edge
    have eq := sigma.trapImg_val lengths hb T obs trap.closed a
    change (W.img a).map Subtype.val = _ at eq
    rw [← eq] at walked
    obtain ⟨value, member, same⟩ := List.mem_map.mp walked
    exact Subtype.ext same ▸ member
  have strong (a b : T) : ∃ k, b ∈ wordIter W.img k a := by
    have reach {c : PisotSpec.Subst.Overlap n}
        (path : Relation.ReflTransGen (sigma.IsChild beta ell) a.val c) :
        ∃ k, ∃ d : T, d.val = c ∧ d ∈ wordIter W.img k a := by
      induction path with
      | refl => exact ⟨0,a,rfl,by simp [wordIter]⟩
      | @tail c e path step ih =>
        obtain ⟨k,d,rfl,occurs⟩ := ih
        let r : T := ⟨e,trap.closed _ d.property _ step⟩
        have emits : r ∈ W.img d := covers step
        exact ⟨k+1,r,rfl,List.mem_flatMap.mpr ⟨d,occurs,emits⟩⟩
    obtain ⟨k,d,eq,seen⟩ := reach (connected a.val a.property b.val b.property)
    exact ⟨k,Subtype.ext eq ▸ seen⟩
  obtain ⟨o, ho, neg, right, v, hv, adjacent⟩ :=
    sigma.cut_free_trap_has_mixed_owners expands lengths trap noSeam seed.property
  let b : T := ⟨o,ho⟩
  let c : T := ⟨v,hv⟩
  have ib : owns b := neg
  have oc : ¬ owns c := by
    change ¬ v.2.2 < 0
    rcases adjacent.2 with first | second | common
    · linarith [first.2.2]
    · linarith [second.2.1, adjacent.1.2]
    · linarith [common.2]
  have keep (a : T) : ∃ d ∈ W.img a, (owns d ↔ owns a) := by
    let d := W.firstL a
    refine ⟨d, ?_, ?_⟩
    · change (W.img a).headD a ∈ W.img a
      cases eq : W.img a with
      | nil => exact (W.ne a eq).elim
      | cons x xs => simp
    · change (d.val.2.2 < 0) ↔ (a.val.2.2 < 0)
      constructor
      · intro hd
        by_contra! ha
        exact (not_lt_of_ge (sigma.trapWord_first_off_nonneg lengths hb T obs trap.closed a ha)) hd
      · intro ha
        exact lt_of_le_of_ne (sigma.trapWord_first_off_nonpos lengths hb T obs trap.closed a ha.le)
          (noSeam _ d.property)
  obtain ⟨R, seen⟩ := common_depth_for_two_classes W.img owns strong b c ib oc keep
  have nonempty : (Finset.univ : Finset T).Nonempty := ⟨seed, Finset.mem_univ _⟩
  obtain ⟨least, _, low⟩ := Finset.exists_min_image Finset.univ weight nonempty
  obtain ⟨most, _, high⟩ := Finset.exists_max_image Finset.univ weight nonempty
  let δ := weight least / (weight most * beta^R)
  have δpos : 0 < δ := div_pos (positive least) (mul_pos (positive most) (pow_pos hb _))
  have splitMass (w : List T) :
      classMass w weight owns + classMass w weight (fun d => ¬ owns d) = (w.map weight).sum := by
    induction w with
    | nil => simp [classMass]
    | cons b w ih =>
      by_cases h : owns b
      all_goals
        simp only [classMass, List.map_cons, List.sum_cons] at ih ⊢
        simp only [h, if_true, if_false, not_true_eq_false, not_false_eq_true]
        linarith only [ih]
  refine ⟨R, 4*δ^2, by positivity, fun a k => ?_⟩
  have tot : 0 < beta^(k+R)*weight a := mul_pos (pow_pos hb _) (positive a)
  have floor (inside : T → Prop) (present : ∀ a, ∃ d ∈ wordIter W.img R a, inside d) :
      δ ≤ classMass (wordIter W.img (k+R) a) weight inside / (beta^(k+R)*weight a) :=
    (le_div_iff₀ tot).mpr (owner_class_mass_floor W.img weight beta _ _ hb
      (positive least) (positive most) (fun b => low b (Finset.mem_univ _))
      (fun b => high b (Finset.mem_univ _)) one inside R present a k)
  have total :
      classMass (wordIter W.img (k+R) a) weight owns / (beta^(k+R)*weight a) +
      classMass (wordIter W.img (k+R) a) weight (fun b => ¬ owns b) /
        (beta^(k+R)*weight a) = 1 := by
    rw [← add_div, splitMass, word_mass W.img weight beta one, div_self tot.ne']
  have loss := (owner_phase_uniform_loss _ _ δ total δpos
    (floor owns fun a => (seen a).1) (floor _ fun a => (seen a).2)).2
  refine ⟨total, loss, fun z => ?_⟩
  rw [owner_phase_coarse_error _ _ z total]
  exact loss.trans (le_add_of_nonneg_right (sq_nonneg _))

end OwnerMass

end PisotSpec.LiteralCutGluing
