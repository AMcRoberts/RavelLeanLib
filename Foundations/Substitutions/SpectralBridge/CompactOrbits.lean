import Mathlib
import Foundations.Substitutions.Geometry.SpectralProfile

/-! Pure discrete spectrum from totally bounded orbits.

A commuting group of isometries of a Hilbert space is given. If the vectors with
totally bounded orbits span a dense subspace, the eigenvectors span a dense
subspace. No measure, continuity or compact group is used. The averaged projection
is a common fixed point of the conjugations on a compact convex set of operators. -/

namespace SpectralBridge.CompactOrbits

open Foundations.Substitutions.Geometry Topology InnerProductSpace

section FixedPoint

variable {Time E : Type*} [CommGroup Time] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Commuting continuous linear maps that preserve a compact convex set have a common fixed point. -/
theorem common_fixed_point (A : Time → E →L[ℝ] E) (mul : ∀ s t, A (s*t) = (A s).comp (A t))
    {C : Set E} (compact : IsCompact C) (convex : Convex ℝ C) (some : C.Nonempty)
    (maps : ∀ t x, x ∈ C → A t x ∈ C) : ∃ x ∈ C, ∀ t, A t x = x := by
  classical
  have comm (s t : Time) (x : E) : A s (A t x) = A t (A s x) := by
    have h₁ := congrArg (fun L : E →L[ℝ] E => L x) (mul s t)
    have h₂ := congrArg (fun L : E →L[ℝ] E => L x) (mul t s)
    simp only [ContinuousLinearMap.comp_apply] at h₁ h₂
    rw [← h₁, ← h₂, mul_comm]
  have powMaps (t : Time) (k : ℕ) (x : E) (hx : x ∈ C) : ((A t)^k) x ∈ C := by
    induction k with
    | zero => simpa using hx
    | succ k ih => rw [pow_succ']; exact maps t _ ih
  let avg : Time × ℕ → E →L[ℝ] E := fun i => ((i.2+1 : ℕ) : ℝ)⁻¹ • ∑ k ∈ Finset.range (i.2+1), (A i.1)^k
  have avgEq (i : Time × ℕ) (x : E) : avg i x = ((i.2+1 : ℕ) : ℝ)⁻¹ • ∑ k ∈ Finset.range (i.2+1), ((A i.1)^k) x := by
    simp [avg]
  have avgMaps (i : Time × ℕ) (x : E) (hx : x ∈ C) : avg i x ∈ C := by
    rw [avgEq, Finset.smul_sum]
    refine convex.sum_mem (fun _ _ => by positivity) ?_ fun k _ => powMaps _ k x hx
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by positivity)
  have powComm (s t : Time) (k l : ℕ) (x : E) : ((A s)^k) (((A t)^l) x) = ((A t)^l) (((A s)^k) x) := by
    have c : Commute (A s) (A t) := ContinuousLinearMap.ext fun x => comm s t x
    exact congrArg (fun L : E →L[ℝ] E => L x) (c.pow_pow k l)
  have avgComm (i j : Time × ℕ) (x : E) : avg i (avg j x) = avg j (avg i x) := by
    rw [avgEq i, avgEq j, avgEq j, avgEq i]
    simp only [map_smul, map_sum, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
    rw [powComm, smul_comm]
  have closed (i : Time × ℕ) : IsClosed (avg i '' C) := (compact.image (avg i).continuous).isClosed
  have finite (u : Finset (Time × ℕ)) : ∃ L : E →L[ℝ] E, (∀ x ∈ C, L x ∈ C) ∧ (∀ i x, avg i (L x) = L (avg i x)) ∧
      ∀ i ∈ u, ∀ x ∈ C, L x ∈ avg i '' C := by
    induction u using Finset.induction_on with
    | empty => exact ⟨ContinuousLinearMap.id ℝ E,fun x hx => hx,fun _ _ => rfl,by simp⟩
    | insert i u _ ih =>
      obtain ⟨L,h₁,h₂,h₃⟩ := ih
      refine ⟨(avg i).comp L,fun x hx => avgMaps i _ (h₁ x hx),fun j x => ?_,fun j hj x hx => ?_⟩
      · simp only [ContinuousLinearMap.comp_apply]
        rw [avgComm, h₂ j]
      · rcases Finset.mem_insert.mp hj with rfl | hj
        · exact ⟨L x,h₁ x hx,rfl⟩
        · simp only [ContinuousLinearMap.comp_apply]
          rw [h₂ i]
          exact h₃ j hj _ (avgMaps i x hx)
  obtain ⟨x,hx,all⟩ := compact.inter_iInter_nonempty (fun i => avg i '' C) closed (by
    intro u
    obtain ⟨L,h₁,_,h₃⟩ := finite u
    obtain ⟨x,hx⟩ := some
    refine ⟨L x,h₁ x hx,?_⟩
    simp only [Set.mem_iInter]
    exact fun i hi => h₃ i hi x hx)
  refine ⟨x,hx,fun t => ?_⟩
  obtain ⟨R,hR⟩ := compact.isBounded.exists_norm_le
  have R0 : 0 ≤ R := (norm_nonneg x).trans (hR x hx)
  have small (m : ℕ) : ‖A t x - x‖ ≤ 2*R/((m:ℝ)+1) := by
    have h := Set.mem_iInter.mp all (t,m)
    obtain ⟨y,hy,rfl⟩ := h
    have e : A t (avg (t,m) y) - avg (t,m) y = ((m+1 : ℕ) : ℝ)⁻¹ • (((A t)^(m+1)) y - y) := by
      rw [avgEq, map_smul, map_sum, ← smul_sub]
      congr 1
      have s : ∑ k ∈ Finset.range (m+1), A t (((A t)^k) y) = ∑ k ∈ Finset.range (m+1), ((A t)^(k+1)) y := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [pow_succ']; rfl
      rw [s, ← Finset.sum_sub_distrib, Finset.sum_range_sub (fun k => ((A t)^k) y)]
      simp
    rw [e, norm_smul]
    have n₁ := hR _ (powMaps t (m+1) y hy)
    have n₂ := hR y hy
    have n₃ := norm_sub_le (((A t)^(m+1)) y) y
    rw [norm_inv, Real.norm_of_nonneg (by positivity), div_eq_inv_mul]
    have n₄ : ‖((A t)^(m+1)) y - y‖ ≤ 2*R := by
      have a : ‖((A t)^(m+1)) y‖ ≤ R := n₁
      have b : ‖y‖ ≤ R := n₂
      have c : ‖((A t)^(m+1)) y - y‖ ≤ ‖((A t)^(m+1)) y‖ + ‖y‖ := n₃
      linarith
    have e₂ : (((m+1 : ℕ) : ℝ))⁻¹ = ((m:ℝ)+1)⁻¹ := by push_cast; rfl
    rw [e₂]
    exact mul_le_mul_of_nonneg_left n₄ (by positivity)
  have lim : Filter.Tendsto (fun m : ℕ => 2*R/((m:ℝ)+1)) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have := ge_of_tendsto' lim small
  exact sub_eq_zero.mp (norm_le_zero_iff.mp this)

end FixedPoint

section Hilbert

variable {Time H : Type*} [CommGroup Time] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The isometry of one time. -/
noncomputable def U (P : SpectralProfile Time H) (t : Time) : H →ₗᵢ[ℂ] H := ⟨P.action t,P.norm_preserving t⟩

theorem U_mul (P : SpectralProfile Time H) (s t : Time) (v : H) : U P (s*t) v = U P s (U P t v) :=
  congrArg (fun L : H →ₗ[ℂ] H => L v) (P.action_mul s t)

theorem U_one (P : SpectralProfile Time H) (v : H) : U P 1 v = v :=
  congrArg (fun L : H →ₗ[ℂ] H => L v) P.action_one

theorem U_comm (P : SpectralProfile Time H) (s t : Time) (v : H) : U P s (U P t v) = U P t (U P s v) := by
  rw [← U_mul, ← U_mul, mul_comm]

theorem U_inv (P : SpectralProfile Time H) (t : Time) (v : H) : U P t (U P t⁻¹ v) = v := by
  rw [← U_mul, mul_inv_cancel, U_one]

theorem U_inv' (P : SpectralProfile Time H) (t : Time) (v : H) : U P t⁻¹ (U P t v) = v := by
  rw [← U_mul, inv_mul_cancel, U_one]

theorem U_adjoint (P : SpectralProfile Time H) (t : Time) (v w : H) : inner ℂ (U P t v) w = inner ℂ v (U P t⁻¹ w) := by
  conv_lhs => rw [← U_inv P t w]
  exact (U P t).inner_map_map _ _

/-- A nonzero finite-dimensional invariant subspace contains an eigenfunction. -/
theorem eigenfunction_of_finite (P : SpectralProfile Time H) (N : ℕ) : ∀ F : Submodule ℂ H, FiniteDimensional ℂ F →
    Module.finrank ℂ F ≤ N → F ≠ ⊥ → (∀ t v, v ∈ F → P.action t v ∈ F) → ∃ v ∈ F, P.IsEigenfunction v := by
  induction N with
  | zero =>
    intro F fd dim ne _
    exact absurd (Submodule.finrank_eq_zero.mp (Nat.le_zero.mp dim)) ne
  | succ N ih =>
    intro F fd dim ne inv
    by_cases scalar : ∀ t, ∃ c : ℂ, ∀ v ∈ F, P.action t v = c • v
    · obtain ⟨v,hv,v0⟩ := (Submodule.ne_bot_iff F).mp ne
      choose c hc using scalar
      have unique (a b : ℂ) (h : a • v = b • v) : a = b := by
        have : (a-b) • v = 0 := by rw [sub_smul, h, sub_self]
        exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right v0)
      refine ⟨v,hv,v0,⟨⟨c,?_⟩,?_⟩,?_,fun t => hc t v hv⟩
      · refine unique _ _ ?_
        rw [← hc 1 v hv, P.action_one]; simp
      · intro s t
        refine unique _ _ ?_
        simp only []
        rw [← hc (s*t) v hv, P.action_mul, LinearMap.comp_apply, hc t v hv, map_smul, hc s v hv, smul_smul, mul_comm]
      · intro t
        have h := P.norm_preserving t v
        rw [hc t v hv, norm_smul] at h
        have n := norm_pos_iff.mpr v0
        have : (‖c t‖ - 1) * ‖v‖ = 0 := by rw [sub_mul, h]; ring
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right n.ne')
    · push Not at scalar
      obtain ⟨t,ht⟩ := scalar
      have : Nontrivial F := Submodule.nontrivial_iff_ne_bot.mpr ne
      let B : Module.End ℂ F := (P.action t).restrict (inv t)
      obtain ⟨c,hc⟩ := Module.End.exists_eigenvalue B
      let G : Submodule ℂ H := (Module.End.eigenspace B c).map F.subtype
      have memG (v : H) : v ∈ G ↔ v ∈ F ∧ P.action t v = c • v := by
        constructor
        · rintro ⟨w,hw,rfl⟩
          refine ⟨w.2,?_⟩
          have := Module.End.mem_eigenspace_iff.mp hw
          exact congrArg Subtype.val this
        · rintro ⟨hv,e⟩
          exact ⟨⟨v,hv⟩,Module.End.mem_eigenspace_iff.mpr (Subtype.ext e),rfl⟩
      have GF : G ≤ F := fun v hv => ((memG v).mp hv).1
      have lt : G < F := by
        refine lt_of_le_of_ne GF fun e => ?_
        obtain ⟨v,hv,n⟩ := ht c
        rw [← e] at hv
        exact n ((memG v).mp hv).2
      have Gne : G ≠ ⊥ := by
        obtain ⟨w,hw⟩ := hc.exists_hasEigenvector
        rw [Submodule.ne_bot_iff]
        refine ⟨w.1,⟨w,hw.1,rfl⟩,fun z => hw.2 (Subtype.ext z)⟩
      have fdG : FiniteDimensional ℂ G := Submodule.finiteDimensional_of_le GF
      have dimG : Module.finrank ℂ G ≤ N := by
        have := Submodule.finrank_lt_finrank_of_lt lt
        omega
      obtain ⟨v,hv,e⟩ := ih G fdG dimG Gne (by
        intro s v hv
        obtain ⟨a,b⟩ := (memG v).mp hv
        refine (memG _).mpr ⟨inv s v a,?_⟩
        have h := U_comm P t s v
        change P.action t (P.action s v) = P.action s (P.action t v) at h
        rw [h, b, map_smul])
      exact ⟨v,GF hv,e⟩

/-- A nonzero vector with totally bounded orbit forces an eigenfunction inside any
closed invariant subspace that contains it. -/
theorem eigenfunction_of_orbit (P : SpectralProfile Time H) (W : Submodule ℂ H) (closedW : IsClosed (W : Set H))
    (inv : ∀ t v, v ∈ W → P.action t v ∈ W) {v : H} (hv : v ∈ W) (v0 : v ≠ 0)
    (bounded : TotallyBounded (Set.range fun t => P.action t v)) : ∃ x ∈ W, P.IsEigenfunction x := by
  classical
  let proj : H → H →L[ℂ] H := fun w => rankOne ℂ w w
  have projApply (w x : H) : proj w x = inner ℂ w x • w := by simp [proj]
  have projCont : Continuous proj := by
    have h := (ContinuousLinearMap.smulRightL ℂ H H).continuous₂.comp ((innerSL ℂ (E := H)).continuous.prodMk continuous_id)
    exact h
  -- the compact convex set
  let O : Set H := closure (Set.range fun t => P.action t v)
  have compactO : IsCompact O := bounded.closure.isCompact_of_isClosed isClosed_closure
  let G : Set (H →L[ℂ] H) := proj '' O
  have compactG : IsCompact G := compactO.image projCont
  let C : Set (H →L[ℂ] H) := closure (convexHull ℝ G)
  have compactC : IsCompact C := by
    have tb : TotallyBounded (convexHull ℝ G) := totallyBounded_convexHull.mpr compactG.totallyBounded
    exact tb.closure.isCompact_of_isClosed isClosed_closure
  have convexC : Convex ℝ C := (convex_convexHull ℝ G).closure
  have inC (w : H) (hw : w ∈ O) : proj w ∈ C := subset_closure (subset_convexHull ℝ G ⟨w,hw,rfl⟩)
  have vO : v ∈ O := subset_closure ⟨1,by simp [P.action_one]⟩
  have orbO (t : Time) (w : H) (hw : w ∈ O) : U P t w ∈ O := by
    have m : Set.MapsTo (U P t) (Set.range fun t => P.action t v) (Set.range fun t => P.action t v) := by
      rintro _ ⟨s,rfl⟩
      exact ⟨t*s,U_mul P t s v⟩
    exact m.closure (U P t).continuous hw
  -- properties of all members of the set
  have all (p : (H →L[ℂ] H) → Prop) (conv : Convex ℝ {S | p S}) (cl : IsClosed {S | p S}) (gen : ∀ w ∈ O, p (proj w)) :
      ∀ S ∈ C, p S := by
    intro S hS
    refine closure_minimal (convexHull_min ?_ conv) cl hS
    rintro _ ⟨w,hw,rfl⟩
    exact gen w hw
  -- conjugations
  let Ad : Time → (H →L[ℂ] H) →L[ℝ] (H →L[ℂ] H) := fun t =>
    (((ContinuousLinearMap.compL ℂ H H H) (U P t).toContinuousLinearMap).comp
      ((ContinuousLinearMap.compL ℂ H H H).flip (U P t⁻¹).toContinuousLinearMap)).restrictScalars ℝ
  have AdApply (t : Time) (S : H →L[ℂ] H) (x : H) : Ad t S x = U P t (S (U P t⁻¹ x)) := by simp [Ad]
  have AdMul (s t : Time) : Ad (s*t) = (Ad s).comp (Ad t) := by
    refine ContinuousLinearMap.ext fun S => ContinuousLinearMap.ext fun x => ?_
    rw [ContinuousLinearMap.comp_apply, AdApply, AdApply, AdApply, U_mul, mul_inv, U_mul, U_comm P s⁻¹ t⁻¹]
  have AdProj (t : Time) (w : H) : Ad t (proj w) = proj (U P t w) := by
    refine ContinuousLinearMap.ext fun x => ?_
    rw [AdApply, projApply, projApply, map_smul, U_adjoint]
  have AdC (t : Time) (S : H →L[ℂ] H) (hS : S ∈ C) : Ad t S ∈ C := by
    refine all (fun S => Ad t S ∈ C) ?_ (isClosed_closure.preimage (Ad t).continuous) ?_ S hS
    · exact convexC.linear_preimage (Ad t).toLinearMap
    · intro w hw
      rw [AdProj]
      exact inC _ (orbO t w hw)
  obtain ⟨T,hT,fixed⟩ := common_fixed_point Ad AdMul compactC convexC ⟨proj v,inC v vO⟩ AdC
  -- the fixed operator
  have symm : (T : H →ₗ[ℂ] H).IsSymmetric := by
    intro x y
    refine all (fun S => inner ℂ (S x) y = inner ℂ x (S y)) ?_ ?_ ?_ T hT
    · intro S hS S' hS' a b _ _ _
      simp only [Set.mem_ofPred_eq] at hS hS' ⊢
      simp only [add_apply, smul_apply, inner_add_left, inner_add_right,
        ← Complex.coe_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, hS, hS']
    · refine isClosed_eq ?_ ?_ <;> fun_prop
    · intro w _
      rw [projApply, projApply, inner_smul_left, inner_smul_right, inner_conj_symm, mul_comm]
  have compactT : IsCompactOperator T := by
    refine all (fun S => IsCompactOperator S) ?_ ?_ ?_ T hT
    · intro S hS S' hS' a b _ _ _
      simp only [Set.mem_ofPred_eq] at hS hS' ⊢
      have h₁ := hS.smul a
      have h₂ := hS'.smul b
      exact h₁.add h₂
    · exact isClosed_setOfPred_isCompactOperator
    · intro w _
      refine ⟨(fun c : ℂ => c • w) '' Metric.closedBall 0 (‖w‖),(isCompact_closedBall _ _).image (by fun_prop),?_⟩
      refine Filter.mem_of_superset (Metric.closedBall_mem_nhds 0 one_pos) fun x hx => ?_
      rw [mem_closedBall_zero_iff] at hx
      refine ⟨inner ℂ w x,?_,(projApply w x).symm⟩
      rw [mem_closedBall_zero_iff]
      refine (norm_inner_le_norm w x).trans ?_
      exact mul_le_of_le_one_right (norm_nonneg w) hx
  have rangeT (x : H) : T x ∈ W := by
    refine all (fun S => S x ∈ W) ?_ ?_ ?_ T hT
    · intro S hS S' hS' a b _ _ _
      simp only [Set.mem_ofPred_eq] at hS hS' ⊢
      rw [add_apply, smul_apply, smul_apply,
        ← Complex.coe_smul, ← Complex.coe_smul]
      exact W.add_mem (W.smul_mem _ hS) (W.smul_mem _ hS')
    · exact closedW.preimage (by fun_prop)
    · intro w hw
      rw [projApply]
      refine W.smul_mem _ ?_
      refine closure_minimal ?_ closedW hw
      rintro _ ⟨t,rfl⟩
      exact inv t v hv
  have commT (t : Time) (x : H) : T (U P t x) = U P t (T x) := by
    have h := congrArg (fun S : H →L[ℂ] H => S (U P t x)) (fixed t)
    simp only [AdApply, U_inv'] at h
    exact h.symm
  have neT : T ≠ 0 := by
    intro z
    have n0 := norm_pos_iff.mpr v0
    obtain ⟨s,fin,cover⟩ := Metric.totallyBounded_iff.mp bounded (‖v‖/2) (by positivity)
    let F := fin.toFinset
    have pos (w : H) (hw : w ∈ O) : ‖v‖^4/16 ≤ ∑ y ∈ F, (inner ℂ y (proj w y)).re := by
      have nw : ‖w‖ = ‖v‖ := by
        have c : IsClosed {x : H | ‖x‖ = ‖v‖} := isClosed_eq continuous_norm continuous_const
        refine closure_minimal ?_ c hw
        rintro _ ⟨t,rfl⟩
        exact P.norm_preserving t v
      have near : ∃ y ∈ s, dist w y ≤ ‖v‖/2 := by
        have c : IsClosed (⋃ y ∈ s, Metric.closedBall y (‖v‖/2)) := fin.isClosed_biUnion fun _ _ => Metric.isClosed_closedBall
        have h := closure_minimal (cover.trans (Set.iUnion₂_mono fun y _ => Metric.ball_subset_closedBall)) c hw
        simpa using h
      obtain ⟨y,hy,d⟩ := near
      have nonneg (y : H) : 0 ≤ (inner ℂ y (proj w y)).re := by
        rw [projApply, inner_smul_right, ← inner_conj_symm y w, Complex.mul_conj, Complex.ofReal_re]
        exact Complex.normSq_nonneg _
      refine le_trans ?_ (Finset.single_le_sum (f := fun y => (inner ℂ y (proj w y)).re) (fun y _ => nonneg y)
        (fin.mem_toFinset.mpr hy))
      have e : (inner ℂ y (proj w y)).re = ‖inner ℂ w y‖^2 := by
        rw [projApply, inner_smul_right, ← inner_conj_symm y w, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      rw [e]
      have low : ‖v‖^2/2 ≤ ‖inner ℂ w y‖ := by
        have split : inner ℂ w y = inner ℂ w w - inner ℂ w (w-y) := by rw [← inner_sub_right]; simp
        have a : ‖inner ℂ w w‖ = ‖v‖^2 := by rw [inner_self_eq_norm_sq_to_K, nw]; simp
        have b : ‖inner ℂ w (w-y)‖ ≤ ‖v‖ * (‖v‖/2) := by
          refine (norm_inner_le_norm _ _).trans ?_
          rw [nw, ← dist_eq_norm]
          exact mul_le_mul_of_nonneg_left d n0.le
        have := norm_sub_norm_le (inner ℂ w w) (inner ℂ w (w-y))
        rw [← split, a] at this
        linear_combination this + b
      linear_combination mul_le_mul low low (by positivity) ((by positivity : (0:ℝ) ≤ ‖v‖^2/2).trans low) + (3/16) * sq_nonneg (‖v‖^2)
    have h := all (fun S => ‖v‖^4/16 ≤ ∑ y ∈ F, (inner ℂ y (S y)).re) (by
        intro S hS S' hS' a b ha hb ab
        simp only [Set.mem_ofPred_eq] at hS hS' ⊢
        have e : ∑ y ∈ F, (inner ℂ y ((a • S + b • S') y)).re =
            a * ∑ y ∈ F, (inner ℂ y (S y)).re + b * ∑ y ∈ F, (inner ℂ y (S' y)).re := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun y _ => ?_
          simp only [add_apply, smul_apply, inner_add_right,
            ← Complex.coe_smul, inner_smul_right, Complex.add_re, Complex.re_ofReal_mul]
        rw [e]
        have h₁ := mul_le_mul_of_nonneg_left hS ha
        have h₂ := mul_le_mul_of_nonneg_left hS' hb
        have : ‖v‖^4/16 = a*(‖v‖^4/16) + b*(‖v‖^4/16) := by rw [← add_mul, ab, one_mul]
        linarith)
      (isClosed_le continuous_const (by fun_prop)) pos T hT
    rw [z] at h
    simp only [zero_apply, inner_zero_right, Complex.zero_re, Finset.sum_const_zero] at h
    have : 0 < ‖v‖^4/16 := by positivity
    linarith
  -- a nonzero eigenvalue with finite-dimensional eigenspace
  have ev : ∃ c : ℂ, c ≠ 0 ∧ Module.End.HasEigenvalue (T : Module.End ℂ H) c := by
    by_contra! none
    exact neT (ContinuousLinearMap.eq_zero_of_forall_hasEigenvalue_eq_zero compactT symm |>.mp fun c hc => by
      by_contra n
      exact none c n hc)
  obtain ⟨c,c0,hc⟩ := ev
  let F := Module.End.eigenspace (T : Module.End ℂ H) c
  have fd : FiniteDimensional ℂ F := ContinuousLinearMap.finite_dimensional_eigenspace compactT c c0
  have memF (x : H) : x ∈ F ↔ T x = c • x := Module.End.mem_eigenspace_iff
  obtain ⟨x,hx,e⟩ := eigenfunction_of_finite P _ F fd le_rfl hc (by
    intro t x hx
    rw [memF] at hx ⊢
    have h := commT t x
    change T (P.action t x) = P.action t (T x) at h
    rw [h, hx, map_smul])
  refine ⟨x,?_,e⟩
  have hx' := (memF x).mp hx
  have : x = c⁻¹ • T x := by rw [hx', smul_smul, inv_mul_cancel₀ c0, one_smul]
  rw [this]
  exact W.smul_mem _ (rangeT x)

/-- Pure discrete spectrum from a dense span of vectors with totally bounded orbits. -/
theorem pureDiscrete_of_compact_orbits (P : SpectralProfile Time H)
    (dense : Dense ((Submodule.span ℂ {v : H | TotallyBounded (Set.range fun t => P.action t v)}) : Set H)) :
    PureDiscreteSpectra P := by
  classical
  let E := (Submodule.span ℂ {v : H | P.IsEigenfunction v}).topologicalClosure
  have closedE : IsClosed (E : Set H) := Submodule.isClosed_topologicalClosure _
  have invE (t : Time) (v : H) (hv : v ∈ E) : P.action t v ∈ E := by
    have m : Set.MapsTo (U P t) (Submodule.span ℂ {v : H | P.IsEigenfunction v} : Set H)
        (Submodule.span ℂ {v : H | P.IsEigenfunction v} : Set H) := by
      intro v hv
      induction hv using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨_,χ,_,h⟩ := id hx
        change P.action t x ∈ _
        rw [h t]
        exact Submodule.smul_mem _ _ (Submodule.subset_span hx)
      | zero => simp
      | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
      | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx
    exact m.closure (U P t).continuous hv
  have : CompleteSpace E := closedE.completeSpace_coe
  have invW (t : Time) (v : H) (hv : v ∈ Eᗮ) : P.action t v ∈ Eᗮ := by
    rw [Submodule.mem_orthogonal'] at hv ⊢
    intro y hy
    have := U_adjoint P t v y
    change inner ℂ (P.action t v) y = _ at this
    rw [this]
    exact hv _ (invE t⁻¹ y hy)
  by_contra no
  have ne : E ≠ ⊤ := by
    intro e
    apply no
    unfold PureDiscreteSpectra
    rw [dense_iff_closure_eq]
    have := congrArg (fun S : Submodule ℂ H => (S : Set H)) e
    simpa [E, Submodule.topologicalClosure_coe] using this
  have neW : Eᗮ ≠ ⊥ := fun h => ne ((Submodule.orthogonal_eq_bot_iff).mp h)
  -- a vector with totally bounded orbit and nonzero projection
  let pr : H →L[ℂ] H := Eᗮ.starProjection
  have commPr (t : Time) (v : H) : pr (P.action t v) = P.action t (pr v) := by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (invW t _ (Submodule.starProjection_apply_mem _ v)) ?_
    intro w hw
    have e : P.action t v - P.action t (pr v) = U P t (v - pr v) := by rw [map_sub]; rfl
    rw [e, U_adjoint]
    exact Submodule.starProjection_inner_eq_zero v _ (invW t⁻¹ w hw)
  obtain ⟨v,hv,v0⟩ : ∃ v, TotallyBounded (Set.range fun t => P.action t v) ∧ pr v ≠ 0 := by
    by_contra! all
    apply neW
    rw [Submodule.eq_bot_iff]
    have zero : ∀ x, pr x = 0 := by
      have cl : IsClosed {x : H | pr x = 0} := isClosed_eq pr.continuous continuous_const
      have sub : ((Submodule.span ℂ {v : H | TotallyBounded (Set.range fun t => P.action t v)}) : Set H) ⊆ {x | pr x = 0} := by
        intro x hx
        induction hx using Submodule.span_induction with
        | mem x hx => exact all x hx
        | zero => simp
        | add x y _ _ hx hy => simp only [Set.mem_ofPred_eq] at *; rw [map_add, hx, hy, add_zero]
        | smul c x _ hx => simp only [Set.mem_ofPred_eq] at *; rw [map_smul, hx, smul_zero]
      intro x
      exact closure_minimal sub cl (dense x)
    intro x hx
    rw [← zero x]
    exact (Submodule.starProjection_eq_self_iff.mpr hx).symm
  have tb : TotallyBounded (Set.range fun t => P.action t (pr v)) := by
    have h := hv.image pr.uniformContinuous
    rw [← Set.range_comp] at h
    have e : (pr ∘ fun t => P.action t v) = fun t => P.action t (pr v) := funext fun t => commPr t v
    rwa [e] at h
  obtain ⟨x,hx,e⟩ := eigenfunction_of_orbit P Eᗮ (Submodule.isClosed_orthogonal E) invW
    (Submodule.starProjection_apply_mem _ v) v0 tb
  have inE : x ∈ E := Submodule.le_topologicalClosure _ (Submodule.subset_span e)
  have := Submodule.inner_right_of_mem_orthogonal inE hx
  exact e.1 (inner_self_eq_zero.mp this)

end Hilbert

end SpectralBridge.CompactOrbits
