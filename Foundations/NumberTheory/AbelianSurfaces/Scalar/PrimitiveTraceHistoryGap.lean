/- Ravel Project, various models
Read a single primitive trace on the coherent first-entry history and
on its actual matched-cut comparison with a geometric backward map. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.MatchedCharacterCorrection

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory Matrix Betti
open PisotSpec PisotSpec.AdelicSadic PisotSpec.NonunitReturnSeparation
open Foundations.Substitutions.Model PisotMassGap
open scoped CategoryTheory.MonObj

noncomputable section

variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p)
local notation "O" => ℤ_[p]
local notation "H" => principalFrame A d.basis
local notation "D" => deepAlgebra (integralDual d.basis (action A)) H
local notation "Y" => principalOrbit A d

/-- The same trace after passage through the saturated history quotient. -/
def stableHistoryTrace (W : Four O)
    (ann : ∀ Z : Four O, Z ∈ (inside D).toSubmodule → (W*Z).trace = 0) :
    StableTate A d →ₗ[O] O :=
  ((inside D).toSubmodule.liftQ
    ((Matrix.traceLinearMap Index O O).comp (LinearMap.mulLeft O W)) (fun _ h => ann _ h)).comp
      (carrierQuotient A d).symm.toLinearMap

theorem stableHistoryTrace_carrier (W X : Four O)
    (ann : ∀ Z : Four O, Z ∈ (inside D).toSubmodule → (W*Z).trace = 0) :
    stableHistoryTrace A d W ann (carrierMatrix A d X) = (W*X).trace := by
  have h : carrierQuotient A d ((inside D).toSubmodule.mkQ X) = carrierMatrix A d X := rfl
  rw [← h,stableHistoryTrace,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
  rfl

variable {n : ℕ} {F : AdelicSadic.Family n}

/-- Read the fixed trace directly on a coherent exit history. -/
theorem stableHistoryTrace_matrix (W X : Four O)
    (ann : ∀ Z : Four O, Z ∈ (inside D).toSubmodule → (W*Z).trace = 0)
    (row : (Fin n → ℤ) →+ O) (l : ℕ) (z : ExitSpace F l) :
    stableHistoryTrace A d W ann (matrixHistory F A d row l X z) =
      row z.val.1 * (W*X).trace := by
  change stableHistoryTrace A d W ann (row z.val.1 • carrierMatrix A d X) = _
  rw [map_smul,stableHistoryTrace_carrier,smul_eq_mul]

theorem stableHistoryTrace_projected (W X : Four O)
    (ann : ∀ Z : Four O, Z ∈ (inside D).toSubmodule → (W*Z).trace = 0)
    (row : (Fin n → ℤ) →+ O) (l m : ℕ) (z : ExitSpace F l) :
    stableHistoryTrace A d W ann
      (projectedReading F A d row l m (fun i => Tate.synth d.basis (X i)) z) =
      row z.val.1 * (W*X).trace := by
  rw [projected_matrix,stableHistoryTrace_matrix]

variable {M : ℕ} (hm : ∀ t ≥ M, absorbed A d t = absorbed A d M)

/-- Transport the actual signed first-entry reading to a common fixed
precision and read it in the same stable cut used by the geometric
comparison. The representative and trace are fixed before the limit. -/
theorem coherentTrace_exit_on_cut (a : F.ι) (W X : Four O) (hit : (W*X).trace = 1)
    (ann : ∀ Z : Four O, Z ∈ (inside D).toSubmodule → (W*Z).trace = 0)
    (row : (Fin n → ℤ) →+ O) (s : ℕ) (c : O) (b : Fin n)
    (times : ℕ → ℕ) (weights : ℕ → ℤ) (seq : ℕ → ℕ) (l : ℕ)
    (z : ExitSpace F l) (k : ℕ)
    (transport : ∀ᶠ j in Filter.atTop,
      k ≤ seq j ∧ ∀ m (u : Index → Integral A p),
        p^(seq j-k) • exitReading F a A d s c m (times (seq j)) b (weights (seq j)) l u z =
          (limitReading F A d row l m u z).val k) :
    ∀ᶠ j in Filter.atTop, k ≤ seq j ∧ ∀ m : ℕ, ∀ le : M ≤ m,
      ∃ y : fullCut A d (m+k) k,
        y.val = p^(seq j-k) • exitReading F a A d s c (m+k) (times (seq j)) b
          (weights (seq j)) l (fun i => Tate.synth d.basis (X i)) z ∧
        matchedCutTrace A d hm m k le W ann y = PadicInt.toZModPow k (row z.val.1) := by
  filter_upwards [transport] with j h
  refine ⟨h.1, fun m le => ?_⟩
  let x := traceTuple A d k (row z.val.1 • X)
  let y := torsionIntoCut A d (m+k) k x
  refine ⟨y,?_,?_⟩
  · rw [h.2]
    change projectOrbit A d.basis H (m+k) (matrixPoints A d.basis k (row z.val.1 • X)) =
      ((row z.val.1) • quotientThread A d (m+k)
        (fun i => Tate.synth d.basis (X i))).val k
    rw [Tate.eval_smul]
    change projectOrbit A d.basis H (m+k) (matrixPoints A d.basis k (row z.val.1 • X)) =
      Tate.digit (row z.val.1) k •
        projectOrbit A d.basis H (m+k) (matrixPoints A d.basis k X)
    rw [← map_nsmul]
    apply congrArg (projectOrbit A d.basis H (m+k))
    funext i
    change (Tate.synth d.basis (row z.val.1 • X i)).val k =
      Tate.digit (row z.val.1) k • (Tate.synth d.basis (X i)).val k
    rw [map_smul,Tate.eval_smul]
  · change matchedCutTrace A d hm m k le W ann (torsionIntoCut A d (m+k) k x) = _
    rw [matchedCutTrace_torsion,← traceOnTorsion_eq_loss A d W ann m k]
    change traceOnLoss A d W ann m k (lossMatrix A d m k (row z.val.1 • X)) = _
    rw [traceOnLoss_apply_matrix,Matrix.mul_smul,Matrix.trace_smul,hit,smul_eq_mul,mul_one]

private theorem primitiveReturnUnit (j k : ℕ) (hj : 0 < j) (t : O) :
    IsUnit (PadicInt.toZModPow k (1 - (p : O)^j*t)) := by
  rw [map_sub,map_one]
  apply IsNilpotent.isUnit_one_sub
  refine ⟨k, ?_⟩
  rw [← map_pow, ← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton,
    mul_pow, ← pow_mul]
  have h : k ≤ j*k := by
    simpa only [one_mul] using Nat.mul_le_mul_right k (show 1 ≤ j from hj)
  exact (pow_dvd_pow (p : O) h).trans (dvd_mul_right _ _)

/-- For a fixed primitive tensor, every geometric comparison reads the
same support on the entire displacement lattice. Its residue is the
original residue times one unit, independent of the displacement. -/
theorem primitiveTrace_history_return_unit (sc : scalarEndomorphisms A)
    (W X : Four O) (hit : (W*X).trace = 1)
    (ann : ∀ Z : Four O, Z ∈ (inside D).toSubmodule → (W*Z).trace = 0)
    (m j k : ℕ) (le : M ≤ m) (hj : 0 < j)
    (f : (Y) (m+k+j) ⟶ (Y) (m+k)) [IsMonHom f] :
    ∃ u : (ZMod (p^k))ˣ, ∀ c : O,
      matchedTraceDifference A d hm m j k le W ann f
        (torsionIntoCut A d (m+k+j) k (traceTuple A d k (c • X))) =
      PadicInt.toZModPow k c * (u : ZMod (p^k)) := by
  obtain ⟨E,e⟩ := matchedTraceDifference_matrix A d hm sc m j k le W ann f
  let t := (W * (E.map (Int.castRingHom O) * X)).trace
  let u := primitiveReturnUnit (p := p) j k hj t
  refine ⟨u.unit,fun c => ?_⟩
  rw [e, IsUnit.unit_spec]
  simp only [Matrix.mul_smul,Matrix.trace_smul,hit,smul_eq_mul,mul_one]
  rw [← map_mul]
  congr 1
  dsimp only [t]
  ring

/-- The native signal is exactly the support of the primitive comparison
on the same offsets, uniformly over all geometric backward maps. -/
theorem primitiveTrace_history_return_signal [Nonempty (Fin n)] (P : LatticePool F) (a : F.ι)
    (row : (Fin n → ℤ) →+ O) (sc : scalarEndomorphisms A)
    (W X : Four O) (hit : (W*X).trace = 1)
    (ann : ∀ Z : Four O, Z ∈ (inside D).toSubmodule → (W*Z).trace = 0)
    (m j k : ℕ) (le : M ≤ m) (hj : 0 < j)
    (f : (Y) (m+k+j) ⟶ (Y) (m+k)) [IsMonHom f] :
    (fun t : (P.packet a).NC =>
      if matchedTraceDifference A d hm m j k le W ann f
          (torsionIntoCut A d (m+k+j) k
            (traceTuple A d k ((row (P.offset t.val)) • X))) = 0
      then (0 : ℝ) else 1) =
    P.signal a (fun _ => (PadicInt.toZModPow k).toAddMonoidHom.comp row) := by
  classical
  obtain ⟨u,h⟩ := primitiveTrace_history_return_unit A d hm sc W X hit ann m j k le hj f
  funext t
  rw [h]
  have e :
      PadicInt.toZModPow k (row (P.offset t.val)) * (u : ZMod (p^k)) = 0 ↔
      PadicInt.toZModPow k (row (P.offset t.val)) = 0 := by
    constructor
    · intro h
      exact (Units.mul_left_inj u).mp (h.trans (zero_mul _).symm)
    · intro h
      rw [h,zero_mul]
  unfold LatticePool.signal
  by_cases zero : PadicInt.toZModPow k (row (P.offset t.val)) = 0 <;> simp [e,zero]

/-- A primitive trace on one coherent first-entry history for every
positive carrier rank. The native lower estimate and the evolved upper
estimate use the support of the very same geometric comparison. -/
theorem positive_carrier_primitive_history_gap (F : AdelicSadic.Family n) (a : F.ι) (i : Fin n)
    (hn : 2 ≤ n) (bad : (p : ℤ) ∣ F.mat.det) (sc : scalarEndomorphisms A)
    (rank : carrierRank A d ≠ 0) :
    ∃ (W X : Four O) (row : (Fin n → ℤ) →+ O) (P : LatticePool F)
      (v : Fin n → ℤ) (seed : (P.packet a).NC) (l : ℕ) (u : Fin n → ℤ),
      letI : Nonempty (P.packet a).NC := ⟨seed⟩
      (W*X).trace = 1 ∧
      ∃ ann : (∀ Z : Four O, Z ∈ (inside D).toSubmodule → (W*Z).trace = 0),
      (∀ (m k : ℕ) (_ : 0 < k) (embed : Closure →ₐ[ℚ] ℂ) (x : torsionQuad (p := p) A k),
        1 / 256 ≤ cyclicTraceEnergy (N := p^k)
          (traceComplexValue embed ∘ traceTorsionCharacter A d W ann m k)
          (traceDirection A d d.basis k) x) ∧
      P.offset seed.val = v ∧ P.FirstExit a seed l u ∧
      stableHistoryTrace A d W ann (matrixHistory F A d row l X (exitEquiv F l v)) = 1 ∧
      0 < (P.packet a).neutralGroundEnergy ∧
      (∃ (s : ℕ) (c : O) (b : Fin n) (times : ℕ → ℕ) (weights : ℕ → ℤ) (seq : ℕ → ℕ),
        StrictMono seq ∧ ∀ (z : ExitSpace F l) (k : ℕ),
        ∀ᶠ j in Filter.atTop, k ≤ seq j ∧ ∀ m : ℕ, ∀ le : M ≤ m,
          ∃ y : fullCut A d (m+k) k,
            y.val = p^(seq j-k) • exitReading F a A d s c (m+k) (times (seq j)) b
              (weights (seq j)) l (fun i => Tate.synth d.basis (X i)) z ∧
            matchedCutTrace A d hm m k le W ann y = PadicInt.toZModPow k (row z.val.1)) ∧
      ∃ L : ℕ, 0 < L ∧ ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧
      ∀ m j k : ℕ, ∀ le : M ≤ m, 0 < j → 0 < k →
      ∀ (f : (Y) (m+k+j) ⟶ (Y) (m+k)), ∀ [IsMonHom f],
      let s : (P.packet a).NC → ℝ := fun t =>
        if matchedTraceDifference A d hm m j k le W ann f
            (torsionIntoCut A d (m+k+j) k
              (traceTuple A d k ((row (P.offset t.val)) • X))) = 0 then 0 else 1
      (P.packet a).neutralGroundEnergy ≤ P.defect a s ∧
      ∀ r : ℕ, P.defect a (((P.packet a).ncKernel.transfer ())^[L*r] s) ≤
        Fintype.card (P.packet a).NC * (q^r)^2 := by
  classical
  obtain ⟨b,W,ann,hit,energy⟩ := rank_pos_trace_fast_witness A d d.basis rank
  let X := contractionConjugation (contractionBasisChange A d d.basis) (contractionGenerator O b)
  obtain ⟨P,v,row,s,c,col,t,B,seq,mono,unit,scale,chosen⟩ :=
    coherent_exit_LCP F a i A d hn bad
  obtain ⟨seed,ev,ex,law⟩ := chosen a
  have off : P.offset seed.val = v := P.offset_eq seed.val v (by rw [ev])
  obtain ⟨l,u,first⟩ := ex
  let : Nonempty (P.packet a).NC := ⟨seed⟩
  let : Nonempty (Fin n) := ⟨i⟩
  have E : 0 < (P.packet a).neutralGroundEnergy :=
    (P.packet a).neutral_ground_positive_iff_access.mpr (P.access a hn)
  obtain ⟨L,dpos,q,qlo,qlt,block⟩ := native_block P a hn p (Fact.out : p.Prime).one_lt
  have qlt' : q < 1 := by
    by_contra! h
    have e : (1 : ℝ) ≤ (p:ℝ)^15 :=
      one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
    exact (not_lt_of_ge (one_le_mul_of_one_le_of_one_le e (one_le_pow₀ h))) qlt
  refine ⟨W,X,row,P,v,seed,l,u,hit,ann,energy,off,first,?_,E,?_,L,dpos,q,qlo,qlt',?_⟩
  · rw [stableHistoryTrace_matrix,hit,mul_one]
    exact unit
  · refine ⟨s,c,col,t,B,seq,mono,fun z k => ?_⟩
    exact coherentTrace_exit_on_cut A d hm a W X hit ann row s c col t B seq l z k
      ((law l u first).2.2.2.2 z k)
  · intro m j k le hj hk f _ s
    have es : s = P.signal a (fun _ => (PadicInt.toZModPow k).toAddMonoidHom.comp row) :=
      primitiveTrace_history_return_signal A d hm P a row sc W X hit ann m j k le hj f
    have one : s seed = 1 := by
      rw [es,LatticePool.signal,if_pos]
      refine ⟨i,?_⟩
      change PadicInt.toZModPow k (row (P.offset seed.val)) ≠ 0
      rw [off,unit,map_one]
      intro h
      have dv : p^k ∣ 1 := (ZMod.natCast_eq_zero_iff 1 (p^k)).mp (by simpa only [Nat.cast_one] using h)
      exact (not_le_of_gt (Nat.one_lt_pow hk.ne' (Fact.out : p.Prime).one_lt))
        (Nat.le_of_dvd Nat.one_pos dv)
    refine ⟨P.coercive a hn s ⟨seed,one⟩,fun r => evolved_defect P a q L r (block r) s ?_⟩
    intro z
    rw [es,LatticePool.signal]
    split <;> norm_num

/-- **Generalized positive-carrier primitive history gap** (coordinate-basis-free and non-`p`
wired): under `carrierRank A d ≠ 0`, the coherent first-entry history gap gives a uniform lower
bound `1 / (card J)^2` on EVERY finite `O`-spanning direction family `B : J → Four O`,
simultaneously has **zero** cyclic energy along EVERY non-`p` good-place Frobenius family in
`principalFrame`, and bounds `neutralGroundEnergy ≤ P.defect` against exponential `q^r` decay. -/
theorem positive_carrier_primitive_history_gap_general (F : AdelicSadic.Family n) (a : F.ι)
    (i : Fin n) (hn : 2 ≤ n) (bad : (p : ℤ) ∣ F.mat.det) (sc : scalarEndomorphisms A)
    (rank : carrierRank A d ≠ 0) :
    ∃ (W X : Four O) (row : (Fin n → ℤ) →+ O) (P : LatticePool F)
      (v : Fin n → ℤ) (seed : (P.packet a).NC) (l : ℕ) (u : Fin n → ℤ),
      letI : Nonempty (P.packet a).NC := ⟨seed⟩
      (W*X).trace = 1 ∧
      ∃ ann : (∀ Z : Four O, Z ∈ (inside D).toSubmodule → (W*Z).trace = 0),
      (∀ {J : Type} [Fintype J] [Nonempty J] (B : J → Four O),
        X ∈ Submodule.span O (Set.range B) →
        ∀ (m k : ℕ) (_ : 0 < k) (embed : Closure →ₐ[ℚ] ℂ) (x : torsionQuad (p := p) A k),
          1 / ((Fintype.card J : ℝ) ^ 2) ≤ cyclicTraceEnergy (N := p^k)
            (traceComplexValue embed ∘ traceTorsionCharacter A d W ann m k)
            (fun j => traceMatrixDirection A d k (B j)) x) ∧
      (∀ {J : Type} [Fintype J] [Nonempty J] {K : Type} [Field K] [NumberField K]
        (badK : Finset (Place K)) (vK : J → Away K p badK) (mK : J → ℕ),
        (∀ j, placesFrob K p badK (vK j) ^ mK j ∈ H) →
        ∀ (r k : ℕ) (embed : Closure →ₐ[ℚ] ℂ) (x : torsionQuad (p := p) A k),
          cyclicTraceEnergy (N := p^k)
            (traceComplexValue embed ∘ traceTorsionCharacter A d W ann r k)
            (fun j => traceNonPDirection A d badK (vK j) (mK j) k) x = 0) ∧
      P.offset seed.val = v ∧ P.FirstExit a seed l u ∧
      stableHistoryTrace A d W ann (matrixHistory F A d row l X (exitEquiv F l v)) = 1 ∧
      0 < (P.packet a).neutralGroundEnergy ∧
      (∃ (s : ℕ) (c : O) (b : Fin n) (times : ℕ → ℕ) (weights : ℕ → ℤ) (seq : ℕ → ℕ),
        StrictMono seq ∧ ∀ (z : ExitSpace F l) (k : ℕ),
        ∀ᶠ j in Filter.atTop, k ≤ seq j ∧ ∀ m : ℕ, ∀ le : M ≤ m,
          ∃ y : fullCut A d (m+k) k,
            y.val = p^(seq j-k) • exitReading F a A d s c (m+k) (times (seq j)) b
              (weights (seq j)) l (fun i => Tate.synth d.basis (X i)) z ∧
            matchedCutTrace A d hm m k le W ann y = PadicInt.toZModPow k (row z.val.1)) ∧
      ∃ L : ℕ, 0 < L ∧ ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧
      ∀ m j k : ℕ, ∀ le : M ≤ m, 0 < j → 0 < k →
      ∀ (f : (Y) (m+k+j) ⟶ (Y) (m+k)), ∀ [IsMonHom f],
      let s : (P.packet a).NC → ℝ := fun t =>
        if matchedTraceDifference A d hm m j k le W ann f
            (torsionIntoCut A d (m+k+j) k
              (traceTuple A d k ((row (P.offset t.val)) • X))) = 0 then 0 else 1
      (P.packet a).neutralGroundEnergy ≤ P.defect a s ∧
      ∀ r : ℕ, P.defect a (((P.packet a).ncKernel.transfer ())^[L*r] s) ≤
        Fintype.card (P.packet a).NC * (q^r)^2 := by
  classical
  obtain ⟨b,W,ann,hit,hgen,hnonp⟩ := rank_pos_trace_fast_witness_general A d d.basis rank
  let X := contractionConjugation (contractionBasisChange A d d.basis) (contractionGenerator O b)
  obtain ⟨P,v,row,s,c,col,t,B,seq,mono,unit,scale,chosen⟩ :=
    coherent_exit_LCP F a i A d hn bad
  obtain ⟨seed,ev,ex,law⟩ := chosen a
  have off : P.offset seed.val = v := P.offset_eq seed.val v (by rw [ev])
  obtain ⟨l,u,first⟩ := ex
  let : Nonempty (P.packet a).NC := ⟨seed⟩
  let : Nonempty (Fin n) := ⟨i⟩
  have E : 0 < (P.packet a).neutralGroundEnergy :=
    (P.packet a).neutral_ground_positive_iff_access.mpr (P.access a hn)
  obtain ⟨L,dpos,q,qlo,qlt,block⟩ := native_block P a hn p (Fact.out : p.Prime).one_lt
  have qlt' : q < 1 := by
    by_contra! h
    have e : (1 : ℝ) ≤ (p:ℝ)^15 :=
      one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
    exact (not_lt_of_ge (one_le_mul_of_one_le_of_one_le e (one_le_pow₀ h))) qlt
  refine ⟨W,X,row,P,v,seed,l,u,hit,ann,hgen,hnonp,off,first,?_,E,?_,L,dpos,q,qlo,qlt',?_⟩
  · rw [stableHistoryTrace_matrix,hit,mul_one]
    exact unit
  · refine ⟨s,c,col,t,B,seq,mono,fun z k => ?_⟩
    exact coherentTrace_exit_on_cut A d hm a W X hit ann row s c col t B seq l z k
      ((law l u first).2.2.2.2 z k)
  · intro m j k le hj hk f _ s
    have es : s = P.signal a (fun _ => (PadicInt.toZModPow k).toAddMonoidHom.comp row) :=
      primitiveTrace_history_return_signal A d hm P a row sc W X hit ann m j k le hj f
    have one : s seed = 1 := by
      rw [es,LatticePool.signal,if_pos]
      refine ⟨i,?_⟩
      change PadicInt.toZModPow k (row (P.offset seed.val)) ≠ 0
      rw [off,unit,map_one]
      intro h
      have dv : p^k ∣ 1 := (ZMod.natCast_eq_zero_iff 1 (p^k)).mp (by simpa only [Nat.cast_one] using h)
      exact (not_le_of_gt (Nat.one_lt_pow hk.ne' (Fact.out : p.Prime).one_lt))
        (Nat.le_of_dvd Nat.one_pos dv)
    refine ⟨P.coercive a hn s ⟨seed,one⟩,fun r => evolved_defect P a q L r (block r) s ?_⟩
    intro z
    rw [es,LatticePool.signal]
    split <;> norm_num

/-- **Non-`p` place discharge of the positive-rank primitive history gap**:
any non-`p` full-algebra witness (two disjoint good places `v₁, v₂ ∤ p` or one good place + one
rank-one inertia witness) eliminates `carrierRank A d ≠ 0` and gives
`carrierRank A d = 0 ∧ uniformFrames A d.basis ∧ allComparisons A d.basis`. -/
theorem no_positive_carrier_gap_of_nonP_places
    {K : Type} [Field K] [NumberField K] (badK : Finset (Place K))
    (v₁ v₂ : Away K p badK)
    (irr₁ : Irreducible ((localMatrix A d.basis (placesFrob K p badK) v₁) ^ (H).index.factorial).charpoly)
    (irr₂ : Irreducible ((localMatrix A d.basis (placesFrob K p badK) v₂) ^ (H).index.factorial).charpoly)
    (hdisj :
      let F₁ := (localMatrix A d.basis (placesFrob K p badK) v₁) ^ (H).index.factorial
      let F₂ := (localMatrix A d.basis (placesFrob K p badK) v₂) ^ (H).index.factorial
      ∀ Z ∈ Algebra.adjoin ℚ_[p] ({F₁} : Set (Four ℚ_[p])),
        Z ∈ Algebra.adjoin ℚ_[p] ({F₂} : Set (Four ℚ_[p])) → ∃ c : ℚ_[p], Z = c • 1) :
    carrierRank A d = 0 ∧ uniformFrames A d.basis ∧ allComparisons A d.basis :=
  carrier_rank_zero_of_nonP_places A d d.basis badK v₁ v₂ irr₁ irr₂ hdisj

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
