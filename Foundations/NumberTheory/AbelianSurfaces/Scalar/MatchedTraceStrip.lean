/- Ravel Project, various models
The signed recut identity for one geometric trace discrepancy. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.PrimitiveTraceHistoryGap
import Foundations.NumberTheory.AbelianSurfaces.Scalar.MatchedCharacterTransfer
import Foundations.Substitutions.Dynamics.RecurrentLoops

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface

open AlgebraicGeometry CategoryTheory Betti Matrix
open PisotSpec PisotSpec.RecurrentLoops PisotSpec.ResetBranching
open PisotSpec.TileChains PisotSpec.NonunitReturnSeparation PisotSpec.UnmatchedDecay PisotSpec.ExposedPairExclusion
open PisotSpec.AdelicSadic Filter Foundations.Substitutions.Model
open scoped CategoryTheory.MonObj

noncomputable section

private theorem splitStrip {G : Type} [AddCommMonoid G] {n : ℕ} {sigma : Subst n} {ell : Fin n → ℝ}
    {S : Finset (Tile n)} {t : ℕ} {a b c : ℝ} (ab : a ≤ b) (bc : b ≤ c)
    (g : Tile n → G) :
    (∑ Q ∈ seg sigma ell t S a c, g Q) =
      (∑ Q ∈ seg sigma ell t S a b, g Q) +
      (∑ Q ∈ seg sigma ell t S b c, g Q) := by
  classical
  rw [← Finset.sum_union]
  · congr 1
    ext Q
    simp only [Finset.mem_union, mem_seg]
    constructor
    · rintro ⟨r,hq,hq'⟩
      by_cases h : rgt ell Q ≤ b
      · exact Or.inl ⟨r,hq,h⟩
      · exact Or.inr ⟨r,lt_of_not_ge h,hq'⟩
    · rintro (⟨r,h,h'⟩ | ⟨r,h,h'⟩)
      · exact ⟨r,h,h'.trans bc⟩
      · exact ⟨r,ab.trans_lt h,h'⟩
  · rw [Finset.disjoint_left]
    intro Q h h'
    exact (mem_seg.mp h').2.1.not_ge (mem_seg.mp h).2.2

private theorem phaseStripCap {n : ℕ} {sigma : Subst n} {ell : Fin n → ℝ} {beta : ℝ}
    (len : sigma.LengthVec beta ell) (expand : 1 < beta)
    {lo hi : ℝ} {S : Finset (Tile n)}
    (family : Family sigma beta ell (fun a b => a = b) lo hi S)
    {t : ℕ} {a b roof : ℝ} (roofPos : 0 ≤ roof) (cap : ∀ i, ell i ≤ roof)
    (ab : a ≤ b) (low : beta^t*lo + roof < a) (high : b < beta^t*hi)
    (g : (Fin n → ℤ) → ℂ) (unit : ∀ z, ‖g z‖ = 1) :
    ‖∑ Q ∈ seg sigma ell t S a b, (ell Q.1 : ℂ) * g Q.2‖ ≤ S.card * (b-a+roof) := by
  classical
  calc
    _ ≤ ∑ Q ∈ seg sigma ell t S a b, ‖(ell Q.1 : ℂ) * g Q.2‖ := norm_sum_le _ _
    _ = ∑ Q ∈ seg sigma ell t S a b, ell Q.1 := by
      simp only [norm_mul, unit, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (len.1 _)]
    _ ≤ _ := by
      have eq := seg_tel len expand family cap roofPos ab low high (observedLength ell)
      simp only [length_add, length_single, add_sub_cancel_left] at eq
      have hb : 0 < beta := zero_lt_one.trans expand
      have ca : (cfg sigma ell S t a).card = S.card :=
        cfg_card len expand (fun _ => rfl) family (by linarith) (by linarith)
      have cb : (cfg sigma ell S t b).card = S.card :=
        cfg_card len expand (fun _ => rfl) family (by linarith) high
      have lower : (S.card : ℝ) * (a-roof) ≤
          ∑ Q ∈ cfg sigma ell S t a, observedLength ell Q.2 := by
        rw [← ca, ← nsmul_eq_mul]
        refine Finset.card_nsmul_le_sum _ _ _ fun Q h => ?_
        obtain ⟨_,_,_,_,bound⟩ := (mem_cfg len hb family (by linarith) (by linarith) Q).mp h
        change a < observedLength ell Q.2 + ell Q.1 at bound
        linarith [cap Q.1]
      have upper : (∑ Q ∈ cfg sigma ell S t b, observedLength ell Q.2) ≤
          (S.card : ℝ) * b := by
        rw [← cb, ← nsmul_eq_mul]
        refine Finset.sum_le_card_nsmul _ _ _ fun Q h => ?_
        obtain ⟨_,_,_,bound,_⟩ := (mem_cfg len hb family (by linarith) high Q).mp h
        exact bound
      rw [eq]
      nlinarith

variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p)
local notation "O" => ℤ_[p]
local notation "H" => principalFrame A d.basis
local notation "D" => deepAlgebra (integralDual d.basis (action A)) H
local notation "Y" => principalOrbit A d

/-- Read the geometric matched/backward comparison on the primitive
exit row, before summing with the signs of the copies. -/
def stripReturnPhase {n M : ℕ} (hm : ∀ t ≥ M, absorbed A d t = absorbed A d M)
    (row : (Fin n → ℤ) →+ O) (m j k : ℕ) (le : M ≤ m)
    (W X : Four O) (ann : ∀ B : Four O, B ∈ (inside D).toSubmodule → (W*B).trace = 0)
    (f : Y (m+k+j) ⟶ Y (m+k)) [IsMonHom f] (embed : Closure →ₐ[ℚ] ℂ)
    (z : Fin n → ℤ) : ℂ :=
  matchedPhase k embed (matchedTraceDifference A d hm m j k le W ann f
    (torsionIntoCut A d (m+k+j) k (traceTuple A d k (row z • X))))

/-- Recut the two actual copies with the same primitive geometric comparison.
The shared interior has one explicit phase coefficient; the endpoint error
is bounded by the two collar lengths, independently of strip width. -/
theorem stripReturnPhase_recut {n M : ℕ} (hm : ∀ t ≥ M, absorbed A d t = absorbed A d M)
    (row : (Fin n → ℤ) →+ O) (sc : scalarEndomorphisms A) (m j k : ℕ)
    (le : M ≤ m) (hj : 0 < j) (W X : Four O) (hit : (W*X).trace = 1)
    (ann : ∀ B : Four O, B ∈ (inside D).toSubmodule → (W*B).trace = 0)
    (f : Y (m+k+j) ⟶ Y (m+k)) [IsMonHom f] (embed : Closure →ₐ[ℚ] ℂ)
    {sigma : Subst n} {ell : Fin n → ℝ} {beta : ℝ}
    (len : sigma.LengthVec beta ell) (expand : 1 < beta)
    {lo hi : ℝ} {S : Finset (Tile n)}
    (family : Family sigma beta ell (fun a b => a = b) lo hi S)
    {t : ℕ} {a b roof : ℝ} {v : Fin n → ℤ}
    (roofPos : 0 ≤ roof) (cap : ∀ i, ell i ≤ roof)
    (vpos : 0 ≤ observedLength ell v) (gap : a + observedLength ell v ≤ b)
    (low : beta^t*lo + roof < a) (high : b + observedLength ell v < beta^t*hi) :
    let L := observedLength ell v
    let g := stripReturnPhase A d hm row m j k le W X ann f embed
    let weight := fun Q : Tile n => (ell Q.1 : ℂ) * g Q.2
    ∃ E : ℂ, ‖E‖ ≤ 2 * (S.card * (L+roof)) ∧
      (∑ Q ∈ copy sigma ell t S 0 a b, weight Q) -
        (∑ Q ∈ copy sigma ell t S v a b, weight Q) =
      (1-g (-v)) * (∑ Q ∈ seg sigma ell t S (a+L) b, weight Q) + E := by
  classical
  intro L g weight
  obtain ⟨u,residue⟩ := primitiveTrace_history_return_unit A d hm sc W X hit ann m j k le hj f
  have eval (z : Fin n → ℤ) :
      g z = matchedPhase k embed (PadicInt.toZModPow k (row z) * (u : ZMod (p^k))) := by
    unfold g stripReturnPhase
    rw [residue]
  have unit (z : Fin n → ℤ) : ‖g z‖ = 1 := by
    rw [eval]
    apply Complex.norm_eq_one_of_pow_eq_one _ (NeZero.ne (p^k))
    change (embed (((finiteRootLog ((primitiveRootTower p).primitive k)).symm
      (PadicInt.toZModPow k (row z) * (u : ZMod (p^k)))).toMul.val : Closure))^(p^k) = 1
    rw [← map_pow, ← Units.val_pow_eq_pow_val]
    simpa only [Units.val_one, map_one] using congrArg (fun a : Closureˣ => embed a.val)
      ((finiteRootLog ((primitiveRootTower p).primitive k)).symm
        (PadicInt.toZModPow k (row z) * (u : ZMod (p^k)))).toMul.property
  have add (z w : Fin n → ℤ) : g (z+w) = g z * g w := by
    rw [eval, eval, eval, map_add, map_add, add_mul, matchedPhase_mul]
  have left : (∑ Q ∈ copy sigma ell t S 0 a b, weight Q) =
      ∑ Q ∈ seg sigma ell t S a b, weight Q := by
    rw [sum_copy]
    simp [obs_zero, ResetBranching.shift]
  have right : (∑ Q ∈ copy sigma ell t S v a b, weight Q) =
      g (-v) * ∑ Q ∈ seg sigma ell t S (a+L) (b+L), weight Q := by
    rw [sum_copy, Finset.mul_sum]
    refine Finset.sum_congr rfl fun Q _ => ?_
    change (ell Q.1 : ℂ) * g (Q.2 + -v) = g (-v) * ((ell Q.1 : ℂ) * g Q.2)
    rw [add]
    ring
  let E := (∑ Q ∈ seg sigma ell t S a (a+L), weight Q) -
    g (-v) * (∑ Q ∈ seg sigma ell t S b (b+L), weight Q)
  have c₁ := phaseStripCap len expand family roofPos cap
    (show a ≤ a+L by linarith) low (show a+L < beta^t*hi by linarith) g unit
  have c₂ := phaseStripCap len expand family roofPos cap
    (show b ≤ b+L by linarith) (show beta^t*lo + roof < b by linarith) high g unit
  refine ⟨E, ?_, ?_⟩
  · unfold E
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, unit, one_mul]
    change ‖∑ Q ∈ seg sigma ell t S a (a+L), (ell Q.1 : ℂ) * g Q.2‖ +
      ‖∑ Q ∈ seg sigma ell t S b (b+L), (ell Q.1 : ℂ) * g Q.2‖ ≤ _
    linarith
  · rw [left, right, splitStrip (show a ≤ a+L by linarith) gap,
      splitStrip gap (show b ≤ b+L by linarith)]
    unfold E
    ring

/-- A single positive-rank witness and a single first exit supply the
cut inputs for every position in a finite recut at a prescribed precision.
The equality is on points before evaluating either map of the comparison. -/
theorem primitive_recut_inputs_from_exit {n : ℕ} (F : AdelicSadic.Family n)
    (a : F.ι) (i : Fin n) (hn : 2 ≤ n) (bad : (p : ℤ) ∣ F.mat.det)
    (hr : carrierRank A d ≠ 0) :
    ∃ (W X : Four O) (row : (Fin n → ℤ) →+ O) (v : Fin n → ℤ) (P : LatticePool F)
      (seed : (P.packet a).NC) (l : ℕ) (u : Fin n → ℤ) (s : ℕ) (c : O) (b : Fin n)
      (times : ℕ → ℕ) (weights : ℕ → ℤ) (seq : ℕ → ℕ),
      (W*X).trace = 1 ∧ row v = 1 ∧
      (∀ B : Four O, B ∈ (inside D).toSubmodule → (W*B).trace = 0) ∧
      P.offset seed.val = v ∧ P.FirstExit a seed l u ∧
      ∀ (V : Finset (Fin n → ℤ)) (k : ℕ), ∀ᶠ t in atTop,
        k ≤ seq t ∧ ∀ z ∈ V, ∀ m : ℕ,
          (torsionIntoCut A d m k (traceTuple A d k (row z • X))).val =
            p^(seq t-k) • exitReading F a A d s c m (times (seq t)) b
              (weights (seq t)) l (fun j => Tate.synth d.basis (X j)) (exitEquiv F l z) := by
  classical
  obtain ⟨i',W,ann,hit,_⟩ := rank_pos_trace_fast_witness A d d.basis hr
  let X := contractionConjugation (contractionBasisChange A d d.basis) (contractionGenerator O i')
  obtain ⟨P,v,row,s,c,b,times,weights,seq,_,one,_,atSeed⟩ := coherent_exit_LCP F a i A d hn bad
  obtain ⟨seed,atPos,⟨l,u,path⟩,data⟩ := atSeed a
  refine ⟨W,X,row,v,P,seed,l,u,s,c,b,times,weights,seq,hit,one,ann,
    P.offset_eq seed.val v (by rw [atPos]),path,?_⟩
  intro V k
  let w := fun j => Tate.synth d.basis (X j)
  have each (z : Fin n → ℤ) :=
    (data l u path).2.2.2.2 (exitEquiv F l z) k
  filter_upwards [((data l u path).2.2.2.2 (exitEquiv F l v) k),
    (eventually_all_finset V).mpr (fun z _ => each z)] with t base common
  refine ⟨base.1,fun z hz m => ?_⟩
  rw [(common z hz).2 m w]
  change projectOrbit A d.basis H m (matrixPoints A d.basis k (row z • X)) =
    (row z • quotientThread A d m w).val k
  rw [Tate.eval_smul]
  change _ = Tate.digit (row z) k • projectOrbit A d.basis H m (matrixPoints A d.basis k X)
  rw [← map_nsmul]
  apply congrArg (projectOrbit A d.basis H m)
  funext j
  change (Tate.synth d.basis (row z • X j)).val k =
    Tate.digit (row z) k • (Tate.synth d.basis (X j)).val k
  rw [map_smul,Tate.eval_smul]


/-- The orbit of a recurrent displacement tests the original primitive row
at one fixed precision, even when its integer orbit determinant is a nonunit. -/
theorem recurrentDisplacement_trace_digit {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ)
    (irr : Irreducible ((B.map (Int.castRingHom ℚ)).charpoly))
    (row : (Fin n → ℤ) →+ O) (v w : Fin n → ℤ) (one : row v = 1) (hw : w ≠ 0) :
    let k := padicValInt p (orbitMatrix B w).det + 1
    ∃ i : Fin n, PadicInt.toZModPow k (row (B^(i : ℕ) *ᵥ w)) ≠ 0 := by
  classical
  intro k
  let P := orbitMatrix B w
  have nz : P.det ≠ 0 := orbit_det_ne_zero B irr w hw
  let r := (PadicInt.toZModPow (p := p) k).toAddMonoidHom.comp row
  by_contra! gone
  have zero (z : Fin n → ℤ) : r (P *ᵥ z) = 0 := by
    have e : P *ᵥ z = ∑ i : Fin n, z i • (B^(i : ℕ) *ᵥ w) := by
      ext j
      simp [P, orbitMatrix, Matrix.mulVec, dotProduct, mul_comm]
    rw [e, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_zsmul, show r (B^(i : ℕ) *ᵥ w) = 0 from gone i, smul_zero]
  have z := zero (P.adjugate *ᵥ v)
  rw [mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, map_zsmul] at z
  have eq : (P.det : ZMod (p^k)) = 0 := by
    simpa [r, one, zsmul_eq_mul] using z
  have div : (p : ℤ)^k ∣ P.det := by
    rw [← Int.natCast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact eq
  rcases (padicValInt_dvd_iff k P.det).mp div with d0 | le
  · exact nz d0
  · change padicValInt p P.det + 1 ≤ padicValInt p P.det at le
    omega

/-- Choose the integer coefficients once and use their additive extension
at every position. Only the coefficient selection takes residues. -/
def stripAdditiveLift {n k : ℕ} (r : (Fin n → ℤ) →+ ZMod (p^k)) : (Fin n → ℤ) →+ ℤ where
  toFun z := ∑ a, (r (Pi.single a 1)).valMinAbs * z a
  map_zero' := by simp
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]

omit [Fact p.Prime] in
theorem stripAdditiveLift_reduce {n k : ℕ} (r : (Fin n → ℤ) →+ ZMod (p^k))
    (z : Fin n → ℤ) : (stripAdditiveLift (p := p) r z : ZMod (p^k)) = r z := by
  classical
  change ((∑ a, (r (Pi.single a 1)).valMinAbs * z a : ℤ) : ZMod (p^k)) = r z
  have basis : (∑ a : Fin n, z a • (Pi.single a 1 : Fin n → ℤ)) = z := by
    ext a
    rw [Finset.sum_apply, Finset.sum_eq_single a]
    · simp
    · intro i _ hi
      simp [Pi.single_eq_of_ne hi.symm]
    · simp
  conv_rhs => rw [← basis, map_sum]
  push_cast
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_zsmul, zsmul_eq_mul, mul_comm]

omit [Fact p.Prime] in
/-- In a common terminal chart the lift of the signed parent difference is
the lift of the *difference of the two prefix corrections*, with the precise
division by the determinant used by the indexed history. -/
theorem stripAdditiveLift_at_merge {n k : ℕ} (r : (Fin n → ℤ) →+ ZMod (p^k))
    (B : Matrix (Fin n) (Fin n) ℤ) (t : ℕ)
    (v w c₁ c₂ : Fin n → ℤ) (merge : B^t *ᵥ v + c₁ = B^t *ᵥ w + c₂) :
    stripAdditiveLift (p := p) r ((B^t).adjugate *ᵥ c₂) -
      stripAdditiveLift (p := p) r ((B^t).adjugate *ᵥ c₁) =
      (B^t).det * (stripAdditiveLift (p := p) r v - stripAdditiveLift (p := p) r w) := by
  let read := stripAdditiveLift (p := p) r
  have h : c₂-c₁ = B^t *ᵥ (v-w) := by
    rw [mulVec_sub]
    calc
      c₂ - c₁ = (B^t *ᵥ w + c₂) - (B^t *ᵥ v + c₁) +
          (B^t *ᵥ v - B^t *ᵥ w) := by abel
      _ = _ := by rw [merge, sub_self, zero_add]
  change read _ - read _ = _
  rw [← map_sub, ← mulVec_sub, h, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec,
    map_zsmul, zsmul_eq_mul, map_sub]
  rfl


omit [Fact p.Prime] in
/-- The two integral terminal readings differ by the difference of their
balanced residues plus a whole-modulus carry. The signed carry is taken
after applying the common adjugate, before division by the determinant. -/
theorem stripAdditiveLift_merge_carry {n k : ℕ} (r : (Fin n → ℤ) →+ ZMod (p^k))
    (B : Matrix (Fin n) (Fin n) ℤ) (t : ℕ) (v w c₁ c₂ : Fin n → ℤ)
    (merge : B^t *ᵥ v + c₁ = B^t *ᵥ w + c₂) :
    ∃ carry : ℤ, let read := stripAdditiveLift (p := p) r
      (B^t).det * (read v - read w) =
        (r ((B^t).adjugate *ᵥ c₂)).valMinAbs - (r ((B^t).adjugate *ᵥ c₁)).valMinAbs +
          (p : ℤ)^k * carry := by
  let read := stripAdditiveLift (p := p) r
  let a := (B^t).adjugate *ᵥ c₂
  let b := (B^t).adjugate *ᵥ c₁
  have liftDiff : ((read a - read b - ((r a).valMinAbs - (r b).valMinAbs) : ℤ) :
      ZMod (p^k)) = 0 := by
    simp only [Int.cast_sub, read, stripAdditiveLift_reduce, ZMod.coe_valMinAbs, sub_self]
  obtain ⟨c,hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp liftDiff
  rw [Int.natCast_pow] at hc
  refine ⟨c, ?_⟩
  change _ = (r a).valMinAbs - (r b).valMinAbs + (p : ℤ)^k * c
  rw [← stripAdditiveLift_at_merge (p := p) r B t v w c₁ c₂ merge, ← hc]
  abel

open PisotSpec.SlowSpan PisotSpec.LevelBalance

omit [Fact p.Prime] in
/-- Decompose the fixed integral lift into length and a contracted direction.
The length term cancels exactly on every closed chain, even after taking
an orbit probe. -/
theorem stripAdditiveLift_closed_moment {n k : ℕ} (r : (Fin n → ℤ) →+ ZMod (p^k))
    {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ} (letter : Fin n)
    (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (len : sigma.LengthVec beta ell) :
    ∃ (I : Type) (_ : Fintype I) (K : (Fin n → ℤ) →+ (I → ℂ)) (θ C c : ℝ)
      (adjusted : (Fin n → ℤ) →+ ℝ), 0 ≤ θ ∧ θ < 1 ∧ 0 ≤ C ∧
      (∀ z, ‖K (sigma.mat *ᵥ z)‖ ≤ θ * ‖K z‖) ∧
      (∀ z, |adjusted z| ≤ C * ‖K z‖) ∧
      (∀ z, (stripAdditiveLift (p := p) r z : ℝ) =
        c * observedLength ell z + adjusted z) ∧
      ∀ (X : Fin n → Lau n), bd X = 0 → ∀ i : ℕ,
        (∑ a, (stripAdditiveLift (p := p) r (sigma.mat^i *ᵥ Pi.single a 1) : ℝ) *
          moment ell X a) =
        ∑ a, adjusted (sigma.mat^i *ᵥ Pi.single a 1) * moment ell X a := by
  obtain ⟨I,fi,K,θ,θ0,θ1,step,split⟩ := DigitOccupancy.full_split sigma letter pisot len
  obtain ⟨c,C,adj,C0,cap,rep⟩ := split fun a => (r (Pi.single a 1)).valMinAbs
  refine ⟨I,fi,K,θ,C,c,adj,θ0,θ1,C0,step,cap,rep,fun X closed i => ?_⟩
  simp_rw [show ∀ z, (stripAdditiveLift (p := p) r z : ℝ) =
      c * observedLength ell z + adj z from rep, add_mul, Finset.sum_add_distrib,
    length_pow len, length_single]
  have zero : (∑ a, c * (beta^i * ell a) * moment ell X a) = 0 := by
    calc
      _ = (c * beta^i) * ∑ a, ell a * moment ell X a := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        ring
      _ = 0 := by rw [moment_len ell closed, mul_zero]
  rw [zero, zero_add]


/-- The additive loop moment with its signed interior term retained.
No annihilation of the moment is used to pay the two endpoints. -/
theorem additive_recut_moment {n : ℕ} {sigma : Subst n} {ell : Fin n → ℝ} {beta : ℝ}
    (len : sigma.LengthVec beta ell) (expand : 1 < beta)
    {lo hi : ℝ} {S : Finset (Tile n)}
    (family : Family sigma beta ell (fun a b => a = b) lo hi S)
    {t : ℕ} {a b roof B : ℝ} {v : Fin n → ℤ}
    (roofPos : 0 ≤ roof) (cap : ∀ i, ell i ≤ roof) (Bpos : 0 ≤ B)
    (vpos : 0 ≤ observedLength ell v) (gap : a + observedLength ell v ≤ b)
    (low : beta^t*lo + roof < a) (high : b + observedLength ell v < beta^t*hi)
    (agreeA : Agree sigma ell S t v a) (agreeB : Agree sigma ell S t v b)
    (φ : (Fin n → ℤ) →+ ℝ)
    (bounded : ∀ Q, Row sigma t S 0 Q → |φ Q.2| ≤ B) :
    let L := observedLength ell v
    let X := loop sigma ell t S v a b
    |(∑ i, φ (Pi.single i 1) * moment ell X i) +
      φ v * ∑ Q ∈ seg sigma ell t S (a+L) (b+L), ell Q.1| ≤
        2 * (B * (S.card * (L+roof))) := by
  classical
  intro L X
  let weight (Q : Tile n) := ell Q.1 * φ Q.2
  let potential (z : Fin n → ℤ) := φ z * observedLength ell z
  have diff (Q : Tile n) :
      potential (Q.2 + Pi.single Q.1 1) - potential Q.2 =
        φ (Pi.single Q.1 1) * observedLength ell Q.2 + weight Q +
          φ (Pi.single Q.1 1) * ell Q.1 := by
    dsimp [potential, weight]
    rw [map_add, length_add, length_single]
    ring
  have closed : bd X = 0 :=
    loop_closed len expand family cap roofPos (by linarith) vpos low high agreeA agreeB
  have aug (c : Fin n → ℝ) :
      (∑ Q ∈ copy sigma ell t S 0 a b, c Q.1) =
        ∑ Q ∈ copy sigma ell t S v a b, c Q.1 := by
    let e (Z : Fin n → Lau n) := ∑ i, c i * ev (fun _ => (1 : ℝ)) (Z i)
    have eChi (T : Finset (Tile n)) : e (chi T) = ∑ Q ∈ T, c Q.1 := by
      unfold e chi
      simp only [Finset.sum_apply, ev_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun Q _ => ?_
      rw [Finset.sum_eq_single Q.1]
      · unfold tl
        rw [Pi.single_eq_same, ev_mon, mul_one]
      · intro i _ hi
        unfold tl
        rw [Pi.single_eq_of_ne hi, ev_zero, mul_zero]
      · simp
    have zero : e X = 0 := by unfold e; simp [aug_zero closed]
    have eSub : e X = e (chi (copy sigma ell t S 0 a b)) - e (chi (copy sigma ell t S v a b)) := by
      unfold e X loop
      simp only [Pi.sub_apply, ev_sub, mul_sub, Finset.sum_sub_distrib]
    rw [eSub, eChi, eChi, sub_eq_zero] at zero
    exact zero
  have signedMoment :
      (∑ i, φ (Pi.single i 1) * moment ell X i) =
        (∑ Q ∈ copy sigma ell t S 0 a b, φ (Pi.single Q.1 1) * observedLength ell Q.2) -
        (∑ Q ∈ copy sigma ell t S v a b, φ (Pi.single Q.1 1) * observedLength ell Q.2) := by
    rw [← moment_chi (fun i => φ (Pi.single i 1)),
      ← moment_chi (fun i => φ (Pi.single i 1)), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold X loop moment
    rw [Pi.sub_apply, ev_sub, mul_sub]
  have tel := copy_tel len expand family cap roofPos (by linarith) vpos low high agreeA agreeB potential
  simp only [diff, Finset.sum_add_distrib] at tel
  rw [aug (fun i => φ (Pi.single i 1) * ell i)] at tel
  have left : (∑ Q ∈ copy sigma ell t S 0 a b, weight Q) =
      ∑ Q ∈ seg sigma ell t S a b, weight Q := by
    rw [sum_copy]
    simp [obs_zero, ResetBranching.shift]
  have right : (∑ Q ∈ copy sigma ell t S v a b, weight Q) =
      (∑ Q ∈ seg sigma ell t S (a+L) (b+L), weight Q) -
        φ v * ∑ Q ∈ seg sigma ell t S (a+L) (b+L), ell Q.1 := by
    rw [sum_copy, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun Q _ => ?_
    change ell Q.1 * φ (Q.2 + -v) = ell Q.1 * φ Q.2 - φ v * ell Q.1
    rw [map_add, map_neg]
    ring
  rw [left, right, splitStrip (show a ≤ a+L by linarith) gap,
    splitStrip gap (show b ≤ b+L by linarith)] at tel
  rw [signedMoment]
  have e :
      (∑ Q ∈ copy sigma ell t S 0 a b, φ (Pi.single Q.1 1) * observedLength ell Q.2) -
        (∑ Q ∈ copy sigma ell t S v a b, φ (Pi.single Q.1 1) * observedLength ell Q.2) +
        φ v * ∑ Q ∈ seg sigma ell t S (a+L) (b+L), ell Q.1 =
      (∑ Q ∈ seg sigma ell t S b (b+L), weight Q) -
        (∑ Q ∈ seg sigma ell t S a (a+L), weight Q) := by linarith
  rw [e]
  have bound {x y : ℝ} (xy : x ≤ y) (lx : beta^t*lo + roof < x)
      (hy : y < beta^t*hi) : |∑ Q ∈ seg sigma ell t S x y, weight Q| ≤
        B * (S.card * (y-x+roof)) := by
    have mass := phaseStripCap len expand family roofPos cap xy lx hy (fun _ => 1) (by simp)
    have small : (∑ Q ∈ seg sigma ell t S x y, ell Q.1) ≤ S.card * (y-x+roof) := by
      have nn : 0 ≤ ∑ Q ∈ seg sigma ell t S x y, ell Q.1 :=
        Finset.sum_nonneg fun Q _ => (len.1 Q.1).le
      simpa only [mul_one, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg nn] using mass
    calc
      _ ≤ ∑ Q ∈ seg sigma ell t S x y, |weight Q| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ B * ∑ Q ∈ seg sigma ell t S x y, ell Q.1 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun Q h => ?_
        dsimp [weight]
        rw [abs_mul, abs_of_pos (len.1 Q.1), mul_comm B]
        exact mul_le_mul_of_nonneg_left (bounded Q (mem_seg.mp h).1) (len.1 Q.1).le
      _ ≤ _ := mul_le_mul_of_nonneg_left small Bpos
  have c₁ := bound (show a ≤ a+L by linarith) low (show a+L < beta^t*hi by linarith)
  have c₂ := bound (show b ≤ b+L by linarith) (show beta^t*lo + roof < b by linarith) high
  refine (abs_sub _ _).trans ?_
  change |∑ Q ∈ seg sigma ell t S b (b+L), weight Q| +
    |∑ Q ∈ seg sigma ell t S a (a+L), weight Q| ≤ _
  have e₁ : a+L-a+roof = L+roof := by ring
  have e₂ : b+L-b+roof = L+roof := by ring
  rw [e₁] at c₁
  rw [e₂] at c₂
  linarith


/-- The additive lift for the *same* geometric comparison used in the strip.
The precision depends on the recurrent displacement and not the window,
target level, gap, or choice of backward map. -/
theorem recurrentDisplacement_return_lift {n M : ℕ} (B : Matrix (Fin n) (Fin n) ℤ)
    (irr : Irreducible ((B.map (Int.castRingHom ℚ)).charpoly))
    (hm : ∀ t ≥ M, absorbed A d t = absorbed A d M)
    (row : (Fin n → ℤ) →+ O) (v w : Fin n → ℤ) (one : row v = 1) (hw : w ≠ 0)
    (sc : scalarEndomorphisms A) (W X : Four O) (hit : (W*X).trace = 1)
    (ann : ∀ B' : Four O, B' ∈ (inside D).toSubmodule → (W*B').trace = 0) :
    let k := padicValInt p (orbitMatrix B w).det + 1
    ∃ i : Fin n, ∀ m j (le : M ≤ m), 0 < j →
      ∀ (f : Y (m+k+j) ⟶ Y (m+k)), ∀ [IsMonHom f],
      ∃ r : (Fin n → ℤ) →+ ZMod (p^k),
        (∀ z, r z = matchedTraceDifference A d hm m j k le W ann f
          (torsionIntoCut A d (m+k+j) k (traceTuple A d k (row z • X)))) ∧
        ((stripAdditiveLift (p := p) r (B^(i : ℕ) *ᵥ w) : ℤ) : ZMod (p^k)) ≠ 0 := by
  intro k
  obtain ⟨i,hi⟩ := recurrentDisplacement_trace_digit B irr row v w one hw
  refine ⟨i,fun m j le hj f _ => ?_⟩
  obtain ⟨u,hu⟩ := primitiveTrace_history_return_unit A d hm sc W X hit ann m j k le hj f
  let r := (AddMonoidHom.mulRight (u : ZMod (p^k))).comp
    ((PadicInt.toZModPow (p := p) k).toAddMonoidHom.comp row)
  refine ⟨r,fun z => (hu (row z)).symm,?_⟩
  rw [stripAdditiveLift_reduce]
  change PadicInt.toZModPow k (row (B^(i : ℕ) *ᵥ w)) * (u : ZMod (p^k)) ≠ 0
  intro z
  apply hi
  apply (Units.mul_left_inj u).mp
  simpa only [zero_mul] using z


/-- An irreducible rational characteristic polynomial of degree `≥ 2` is not divisible by `X`,
so the integer matrix is invertible over `ℚ`. -/
theorem det_ne_zero_of_irreducible_charpoly {n : ℕ} (hn : 2 ≤ n)
    (B : Matrix (Fin n) (Fin n) ℤ) (irr : Irreducible ((B.map (Int.castRingHom ℚ)).charpoly)) :
    B.det ≠ 0 := by
  intro h
  set f := (B.map (Int.castRingHom ℚ)).charpoly with hf
  have hdet : (B.map (Int.castRingHom ℚ)).det = 0 := by
    have e := (Int.castRingHom ℚ).map_det B
    rw [h, map_zero] at e
    exact e.symm
  have c0 : f.coeff 0 = 0 := by
    have e := Matrix.det_eq_sign_charpoly_coeff (B.map (Int.castRingHom ℚ))
    rw [hdet] at e
    exact (mul_eq_zero.mp e.symm).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  obtain ⟨g, hg⟩ := Polynomial.X_dvd_iff.mpr c0
  rcases irr.isUnit_or_isUnit hg with hu | hu
  · exact Polynomial.not_isUnit_X hu
  · have deg : f.natDegree = n := by
      rw [hf, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    have one : f.natDegree = 1 := by
      rw [hg, Polynomial.natDegree_mul Polynomial.X_ne_zero hu.ne_zero,
        Polynomial.natDegree_eq_zero_of_isUnit hu, Polynomial.natDegree_X]
    omega

omit [Fact p.Prime] in
/-- The real length subtraction does not erase all orbit probes of the
recurrent displacement. The proof still uses the integral orbit columns. It needs only that a
length-blind vector is killed by `Bⁿ` (the general `contracted_data` form); irreducibility
makes `Bⁿ` invertible. -/
theorem adjustedDisplacement_probe {n k : ℕ} (hn : 2 ≤ n)
    (B : Matrix (Fin n) (Fin n) ℤ)
    (irr : Irreducible ((B.map (Int.castRingHom ℚ)).charpoly))
    (w z : Fin n → ℤ) (hw : w ≠ 0)
    (r : (Fin n → ℤ) →+ ZMod (p^k)) (detected : r z ≠ 0)
    (ell : Fin n → ℝ) (faithful : ∀ x, observedLength ell x = 0 → B^n *ᵥ x = 0)
    (c : ℝ) (adj : (Fin n → ℤ) →+ ℝ)
    (split : ∀ x, (stripAdditiveLift (p := p) r x : ℝ) =
      c * observedLength ell x + adj x) :
    ∃ i : Fin n, adj (B^(i : ℕ) *ᵥ w) ≠ 0 := by
  classical
  let : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  let P := orbitMatrix B w
  have nonzero : P.det ≠ 0 := orbit_det_ne_zero B irr w hw
  by_contra! gone
  have az (x : Fin n → ℤ) : adj x = 0 := by
    have t (y : Fin n → ℤ) : adj (P *ᵥ y) = 0 := by
      have e : P *ᵥ y = ∑ i : Fin n, y i • (B^(i : ℕ) *ᵥ w) := by
        ext j
        simp [P, orbitMatrix, Matrix.mulVec, dotProduct, mul_comm]
      rw [e, map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [map_zsmul, gone i, smul_zero]
    have e := t (P.adjugate *ᵥ x)
    rw [mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, map_zsmul, zsmul_eq_mul] at e
    exact (mul_eq_zero.mp e).resolve_left (by exact_mod_cast nonzero)
  have nz : stripAdditiveLift (p := p) r z ≠ 0 := by
    intro h
    apply detected
    rw [← stripAdditiveLift_reduce (p := p) r z, h, Int.cast_zero]
  have cn : c ≠ 0 := by
    intro h
    apply nz
    exact_mod_cast (show (stripAdditiveLift (p := p) r z : ℝ) = 0 by rw [split, az, h, zero_mul, add_zero])
  let q (i : Fin n) := (r (Pi.single i 1)).valMinAbs
  have hit : ∃ i, q i ≠ 0 := by
    by_contra! h
    apply nz
    change ∑ i, q i * z i = 0
    simp [h]
  obtain ⟨i,hi⟩ := hit
  obtain ⟨j,hj⟩ := exists_ne i
  let u : Fin n → ℤ := q j • Pi.single i 1 - q i • Pi.single j 1
  have read (a : Fin n) : stripAdditiveLift (p := p) r (Pi.single a 1) = q a := by
    change (∑ i, q i * (Pi.single a 1 : Fin n → ℤ) i) = q a
    rw [Finset.sum_eq_single a]
    · simp
    · intro i _ h
      simp [Pi.single_eq_of_ne h]
    · simp
  have u0 : stripAdditiveLift (p := p) r u = 0 := by
    rw [show u = q j • Pi.single i 1 - q i • Pi.single j 1 from rfl, map_sub,
      map_zsmul, map_zsmul, read, read, zsmul_eq_mul, zsmul_eq_mul]
    change q j * q i - q i * q j = 0
    ring
  have e := split u
  rw [u0, Int.cast_zero, az, add_zero] at e
  have zero : u = 0 := by
    have killed := faithful u ((mul_eq_zero.mp e.symm).resolve_left cn)
    have dB : (B^n).det ≠ 0 := by
      rw [Matrix.det_pow]
      exact pow_ne_zero _ (det_ne_zero_of_irreducible_charpoly hn B irr)
    exact Matrix.eq_zero_of_mulVec_eq_zero dB killed
  have h := congrFun zero j
  change q j * (Pi.single i 1 : Fin n → ℤ) j - q i * (Pi.single j 1 : Fin n → ℤ) j = 0 at h
  simp [Pi.single_eq_of_ne hj, hi] at h


private theorem recut_length_lower {n : ℕ} {sigma : Subst n} {ell : Fin n → ℝ} {beta : ℝ}
    (len : sigma.LengthVec beta ell) (expand : 1 < beta)
    {lo hi : ℝ} {S : Finset (Tile n)}
    (family : ResetBranching.Family sigma beta ell (fun a b => a = b) lo hi S)
    {t : ℕ} {a b roof : ℝ} (roofPos : 0 ≤ roof) (cap : ∀ i, ell i ≤ roof)
    (ab : a ≤ b) (low : beta^t*lo + roof < a) (high : b < beta^t*hi) :
    (S.card : ℝ) * (b-a-roof) ≤ ∑ Q ∈ seg sigma ell t S a b, ell Q.1 := by
  classical
  have eq := seg_tel len expand family cap roofPos ab low high (observedLength ell)
  simp only [length_add, length_single, add_sub_cancel_left] at eq
  have hb : 0 < beta := zero_lt_one.trans expand
  have ca : (cfg sigma ell S t a).card = S.card :=
    cfg_card len expand (fun _ => rfl) family (by linarith) (by linarith)
  have cb : (cfg sigma ell S t b).card = S.card :=
    cfg_card len expand (fun _ => rfl) family (by linarith) high
  have upper : (∑ Q ∈ cfg sigma ell S t a, observedLength ell Q.2) ≤ (S.card : ℝ) * a := by
    rw [← ca, ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun Q h => ?_
    obtain ⟨_,_,_,e,_⟩ := (mem_cfg len hb family (by linarith) (by linarith) Q).mp h
    exact e
  have lower : (S.card : ℝ) * (b-roof) ≤ ∑ Q ∈ cfg sigma ell S t b, observedLength ell Q.2 := by
    rw [← cb, ← nsmul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun Q h => ?_
    obtain ⟨_,_,_,_,e⟩ := (mem_cfg len hb family (by linarith) high Q).mp h
    change b < observedLength ell Q.2 + ell Q.1 at e
    linarith [cap Q.1]
  rw [eq]
  nlinarith

open PisotSpec.LongLoops PisotSpec.DigitOccupancy

set_option maxHeartbeats 750000 in
/-- On a single recurrent family, the actual backward comparison has a
fixed additive probe with a linear signed moment. Both the precision and
the probe are chosen before the window is widened. -/
theorem recurrentReturn_additive_growth {n M : ℕ} (hm : ∀ t ≥ M, absorbed A d t = absorbed A d M)
    {sigma : Subst n} {ell : Fin n → ℝ} {beta : ℝ}
    (letter : Fin n) (hn : 2 ≤ n) (len : sigma.LengthVec beta ell)
    (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (irr : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (row : (Fin n → ℤ) →+ O) (v : Fin n → ℤ) (one : row v = 1)
    (sc : scalarEndomorphisms A) (W X : Four O) (hit : (W*X).trace = 1)
    (ann : ∀ B : Four O, B ∈ (inside D).toSubmodule → (W*B).trace = 0) :
    ∃ (w : Fin n → ℤ) (k : ℕ), k = padicValInt p (orbitMatrix sigma.mat w).det + 1 ∧
      ∀ m j (le : M ≤ m), 0 < j → ∀ (f : Y (m+k+j) ⟶ Y (m+k)), ∀ [IsMonHom f],
      ∃ (r : (Fin n → ℤ) →+ ZMod (p^k)) (i : Fin n) (δ C : ℝ),
        (∀ z, r z = matchedTraceDifference A d hm m j k le W ann f
          (torsionIntoCut A d (m+k+j) k (traceTuple A d k (row z • X)))) ∧ 0 < δ ∧
        ∀ R : ℝ, ∃ Z : Fin n → Lau n, bd Z = 0 ∧ Slow sigma ell Z ∧
          δ*R - C ≤ |∑ a, (stripAdditiveLift (p := p) r (sigma.mat^(i : ℕ) *ᵥ Pi.single a 1) : ℝ) *
            moment ell Z a| := by
  classical
  have expand := pisot.2.1
  obtain ⟨lo,hi,S,family,nonempty,_⟩ := PisotSpec.NoRealTrap.largest_family letter pisot len
  obtain ⟨I,fi,K,Bc,_,cuts,decay,finite,_,faithful⟩ := contracted_data sigma letter pisot len
  obtain ⟨I',fi',K',θ,hθ,hθ',shrink,split⟩ := full_split sigma letter pisot len
  let B' := cutRadius sigma K' θ
  obtain ⟨⟨Bpos',cuts'⟩,contract'⟩ := contraction_data sigma K' θ hθ hθ' shrink
  obtain ⟨T,rows⟩ := row_bound S K' B' (fun m r a => by simpa using cuts' 0 m r a)
    (fun N => ⟨_, fun _ hm => contract_le_one sigma K' hθ hθ' contract' N hm⟩)
  let roof := ∑ a : Fin n, ell a
  have cap (a : Fin n) : ell a ≤ roof := Finset.single_le_sum
    (fun b _ => (len.1 b).le) (Finset.mem_univ a)
  have roofPos : 0 < roof := (len.1 letter).trans_le (cap letter)
  obtain ⟨w,positive,_,recut⟩ := loops_exist len expand K Bc cuts decay finite family nonempty cap roofPos T
  have wne : w ≠ 0 := by rintro rfl; exact (lt_irrefl (0 : ℝ)) (by simpa only [obs_zero] using positive)
  let k := padicValInt p (orbitMatrix sigma.mat w).det + 1
  refine ⟨w,k,rfl,?_⟩
  intro m j le hj f _
  obtain ⟨i₀,read⟩ := recurrentDisplacement_return_lift A d sigma.mat irr hm row v w one wne sc W X hit ann
  obtain ⟨r,residue,detected⟩ := read m j le hj f
  let lift := stripAdditiveLift (p := p) r
  have hit' : r (sigma.mat^(i₀ : ℕ) *ᵥ w) ≠ 0 := by
    rw [stripAdditiveLift_reduce] at detected
    exact detected
  obtain ⟨c,C,adj,Cpos,small,rep⟩ := split fun a => (r (Pi.single a 1)).valMinAbs
  have rep' (z : Fin n → ℤ) : (lift z : ℝ) = c * observedLength ell z + adj z := rep z
  obtain ⟨i,probe⟩ := adjustedDisplacement_probe hn sigma.mat irr w _ wne r hit' ell faithful c adj rep'
  let φ : (Fin n → ℤ) →+ ℝ := adj.comp (sigma.mat^(i : ℕ)).mulVecLin.toAddMonoidHom
  let capCost := C*(1+B')
  let δ := |φ w| * (S.card : ℝ)
  have δpos : 0 < δ := mul_pos (abs_pos.mpr probe)
    (by exact_mod_cast Finset.card_pos.mpr nonempty)
  refine ⟨r,i,δ,δ*roof+2*(capCost*(S.card*(observedLength ell w+roof))),residue,δpos,?_⟩
  intro R
  obtain ⟨t,a,b,ht,_,width,low,high,ha,hb⟩ := recut (max R (observedLength ell w))
  have gap : a + observedLength ell w ≤ b := by
    linarith [(le_max_right R (observedLength ell w)).trans width]
  let Z := loop sigma ell t S w a b
  have closed : bd Z = 0 :=
    loop_closed len expand family cap roofPos.le (by linarith) positive.le low high ha hb
  have bounded (Q : Tile n) (hQ : Row sigma t S 0 Q) : |φ Q.2| ≤ capCost := by
    have advance (j : ℕ) (x : Fin n → ℤ) : ‖K' (sigma.mat^j *ᵥ x)‖ ≤ ‖K' x‖ := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [pow_succ', ← mulVec_mulVec]
        exact (shrink _).trans ((mul_le_of_le_one_left (norm_nonneg _) hθ'.le).trans ih)
    exact (small _).trans (mul_le_mul_of_nonneg_left
      ((advance _ _).trans (rows t ht Q hQ)) Cpos)
  have area := additive_recut_moment len expand family roofPos.le cap
    (show 0 ≤ capCost by dsimp [capCost]; positivity) positive.le gap low high ha hb φ bounded
  dsimp only at area
  let mass := ∑ Q ∈ seg sigma ell t S (a+observedLength ell w) (b+observedLength ell w), ell Q.1
  have floor : (S.card : ℝ) * (b-a-roof) ≤ mass := by
    have h := recut_length_lower len expand family roofPos.le cap
      (show a+observedLength ell w ≤ b+observedLength ell w by linarith)
      (show beta^t*lo + roof < a+observedLength ell w by linarith) high
    have e : b+observedLength ell w-(a+observedLength ell w)-roof = b-a-roof := by ring
    rwa [e] at h
  have mass0 : 0 ≤ mass := Finset.sum_nonneg fun Q _ => (len.1 Q.1).le
  have realRead :
      (∑ a, (lift (sigma.mat^(i : ℕ) *ᵥ Pi.single a 1) : ℝ) * moment ell Z a) =
        ∑ a, φ (Pi.single a 1) * moment ell Z a := by
    simp_rw [rep', add_mul, Finset.sum_add_distrib, length_pow len, length_single]
    change (∑ a, c * (beta^(i : ℕ) * ell a) * moment ell Z a) + _ = _
    have zero : (∑ a, c * (beta^(i : ℕ) * ell a) * moment ell Z a) = 0 := by
      calc
        _ = (c * beta^(i : ℕ)) * ∑ a, ell a * moment ell Z a := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          ring
        _ = 0 := by rw [moment_len ell closed, mul_zero]
    rw [zero, zero_add]
    rfl
  refine ⟨Z,closed,PisotSpec.NoRealTrap.every_closed_slow pisot
    (PisotSpec.NoRealTrap.onlyLength_of_det pisot len
      (det_ne_zero_of_irreducible_charpoly hn sigma.mat irr)) len Z closed,?_⟩
  change δ * R - _ ≤ |∑ a, (lift (sigma.mat^(i : ℕ) *ᵥ Pi.single a 1) : ℝ) * moment ell Z a|
  rw [realRead]
  let J := ∑ a, φ (Pi.single a 1) * moment ell Z a
  have triangle : |φ w| * mass ≤ |J| + 2 * (capCost * (S.card * (observedLength ell w+roof))) := by
    rw [← abs_of_nonneg mass0, ← abs_mul]
    calc
      |φ w * mass| = |(J+φ w*mass)-J| := by ring_nf
      _ ≤ |J+φ w*mass| + |J| := abs_sub _ _
      _ ≤ _ := by linarith [area]
  have span := mul_le_mul_of_nonneg_left ((le_max_left _ _).trans width) δpos.le
  have main := mul_le_mul_of_nonneg_left floor (abs_nonneg (φ w))
  dsimp only [δ] at span ⊢
  change _ ≤ |J|
  linarith [show |φ w| * (S.card * (b-a-roof)) =
    |φ w| * S.card * (b-a) - (|φ w| * S.card) * roof by ring]


/-- Recut the carry itself on the same two copies. The endpoint terms
use the contracted lift minus its balanced residue; the remaining
interior term is the signed residue difference on the translated copy. -/
theorem additiveCarry_recut {n k : ℕ} (r : (Fin n → ℤ) →+ ZMod (p^k))
    {sigma : Subst n} {ell : Fin n → ℝ} {beta : ℝ}
    (len : sigma.LengthVec beta ell) (expand : 1 < beta)
    {lo hi : ℝ} {S : Finset (Tile n)}
    (family : ResetBranching.Family sigma beta ell (fun a b => a = b) lo hi S)
    {t : ℕ} {a b roof B : ℝ} {v : Fin n → ℤ}
    (roofPos : 0 ≤ roof) (cap : ∀ i, ell i ≤ roof) (Bpos : 0 ≤ B)
    (vpos : 0 ≤ observedLength ell v) (gap : a+observedLength ell v ≤ b)
    (low : beta^t*lo + roof < a) (high : b+observedLength ell v < beta^t*hi)
    (adj : (Fin n → ℤ) →+ ℝ) (c : ℝ)
    (rep : ∀ z, (stripAdditiveLift (p := p) r z : ℝ) = c * observedLength ell z + adj z)
    (bounded : ∀ Q, Row sigma t S 0 Q → |adj Q.2| ≤ B) :
    let L := observedLength ell v
    let residue := fun z => ((r z).valMinAbs : ℝ)
    let carry := fun z => (stripAdditiveLift (p := p) r z : ℝ) - c * observedLength ell z - residue z
    ∃ E : ℝ, |E| ≤ 2 * ((B + (p:ℝ)^k/2) * (S.card * (L+roof))) ∧
      (∑ Q ∈ copy sigma ell t S 0 a b, ell Q.1 * carry Q.2) -
        (∑ Q ∈ copy sigma ell t S v a b, ell Q.1 * carry Q.2) =
      adj v * (∑ Q ∈ seg sigma ell t S (a+L) (b+L), ell Q.1) -
        (∑ Q ∈ seg sigma ell t S (a+L) (b+L), ell Q.1 * (residue Q.2 - residue (Q.2-v))) + E := by
  classical
  intro L residue carry
  let weight (Q : Tile n) := ell Q.1 * carry Q.2
  let E := (∑ Q ∈ seg sigma ell t S a (a+L), weight Q) -
    ∑ Q ∈ seg sigma ell t S b (b+L), weight Q
  have carry_eq (z : Fin n → ℤ) : carry z = adj z - residue z := by
    dsimp [carry]
    rw [rep]
    ring
  have step (z : Fin n → ℤ) :
      carry z - carry (z-v) = adj v - (residue z - residue (z-v)) := by
    rw [carry_eq, carry_eq, map_sub]
    ring
  have left : (∑ Q ∈ copy sigma ell t S 0 a b, weight Q) =
      ∑ Q ∈ seg sigma ell t S a b, weight Q := by
    rw [sum_copy]
    simp [obs_zero, ResetBranching.shift]
  have right : (∑ Q ∈ copy sigma ell t S v a b, weight Q) =
      (∑ Q ∈ seg sigma ell t S (a+L) (b+L), weight Q) -
        (∑ Q ∈ seg sigma ell t S (a+L) (b+L), ell Q.1 * adj v) +
        (∑ Q ∈ seg sigma ell t S (a+L) (b+L), ell Q.1 * (residue Q.2 - residue (Q.2-v))) := by
    rw [sum_copy, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun Q _ => ?_
    change ell Q.1 * carry (Q.2 - v) =
      ell Q.1 * carry Q.2 - ell Q.1 * adj v +
        ell Q.1 * (residue Q.2 - residue (Q.2-v))
    have h : carry (Q.2 - v) = carry Q.2 - adj v + (residue Q.2 - residue (Q.2-v)) := by
      linarith only [step Q.2]
    rw [h]
    ring
  have factor :
      (∑ Q ∈ seg sigma ell t S (a+L) (b+L), ell Q.1 * adj v) =
      adj v * ∑ Q ∈ seg sigma ell t S (a+L) (b+L), ell Q.1 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun Q _ => mul_comm _ _
  have carryCap (Q : Tile n) (hQ : Row sigma t S 0 Q) :
      |carry Q.2| ≤ B + (p:ℝ)^k/2 := by
    have e := (r Q.2).valMinAbs_mem_Ioc
    have lo' : (-(p^k : ℕ) : ℤ) < (r Q.2).valMinAbs * 2 := e.1
    have hi' : (r Q.2).valMinAbs * 2 ≤ (p^k : ℕ) := e.2
    have loR : -((p:ℝ)^k) < (residue Q.2) * 2 := by dsimp only [residue]; exact_mod_cast lo'
    have hiR : (residue Q.2) * 2 ≤ (p:ℝ)^k := by dsimp only [residue]; exact_mod_cast hi'
    have absR : |residue Q.2| ≤ (p:ℝ)^k/2 := abs_le.mpr ⟨by linarith,by linarith⟩
    rw [carry_eq]
    exact (abs_sub _ _).trans (add_le_add (bounded Q hQ) absR)
  have capSum {x y : ℝ} (xy : x ≤ y) (lx : beta^t*lo + roof < x) (hy : y < beta^t*hi) :
      |∑ Q ∈ seg sigma ell t S x y, weight Q| ≤ (B+(p:ℝ)^k/2) * (S.card * (y-x+roof)) := by
    have mass := phaseStripCap len expand family roofPos cap xy lx hy (fun _ => 1) (by simp)
    have nn : 0 ≤ ∑ Q ∈ seg sigma ell t S x y, ell Q.1 :=
      Finset.sum_nonneg fun Q _ => (len.1 Q.1).le
    have total : (∑ Q ∈ seg sigma ell t S x y, ell Q.1) ≤ (S.card : ℝ) * (y-x+roof) := by
      simpa only [mul_one, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg nn] using mass
    calc
      _ ≤ ∑ Q ∈ seg sigma ell t S x y, |weight Q| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ (B+(p:ℝ)^k/2) * ∑ Q ∈ seg sigma ell t S x y, ell Q.1 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun Q h => ?_
        dsimp [weight]
        rw [abs_mul, abs_of_pos (len.1 Q.1), mul_comm (B + (p:ℝ)^k / 2)]
        exact mul_le_mul_of_nonneg_left (carryCap Q (mem_seg.mp h).1) (len.1 Q.1).le
      _ ≤ _ := mul_le_mul_of_nonneg_left total (by positivity)
  refine ⟨E, ?_, ?_⟩
  · unfold E
    refine (abs_sub _ _).trans ?_
    have c₁ := capSum (show a ≤ a+L by linarith) low (show a+L < beta^t*hi by linarith)
    have c₂ := capSum (show b ≤ b+L by linarith) (show beta^t*lo + roof < b by linarith) high
    have e₁ : a+L-a+roof = L+roof := by ring
    have e₂ : b+L-b+roof = L+roof := by ring
    rw [e₁] at c₁
    rw [e₂] at c₂
    linarith
  · change (∑ Q ∈ copy sigma ell t S 0 a b, weight Q) -
      (∑ Q ∈ copy sigma ell t S v a b, weight Q) = _
    rw [left, right, factor, splitStrip (show a ≤ a+L by linarith) gap,
      splitStrip gap (show b ≤ b+L by linarith)]
    unfold E
    ring


omit [Fact p.Prime] in
/-- The normalized adjugate transports the full additive moment exactly.
There is no residue reduction in this identity. -/
theorem inflated_stripAdditiveLift_moment {n k : ℕ} (r : (Fin n → ℤ) →+ ZMod (p^k))
    {sigma : Subst n} {ell : Fin n → ℝ} {beta : ℝ}
    (len : sigma.LengthVec beta ell) (det : sigma.mat.det ≠ 0)
    (Z : Fin n → Lau n) (closed : bd Z = 0) (t : ℕ) :
    let lift := stripAdditiveLift (p := p) r
    (∑ a, ((lift ((sigma.mat^t).adjugate *ᵥ Pi.single a 1) : ℝ) / ((sigma.mat^t).det : ℝ)) *
      moment ell (infl sigma t Z) a) =
      beta^t * ∑ a, (lift (Pi.single a 1) : ℝ) * moment ell Z a := by
  classical
  intro lift
  let q : Fin n → ℝ := fun a => (lift ((sigma.mat^t).adjugate *ᵥ Pi.single a 1) : ℝ) /
    ((sigma.mat^t).det : ℝ)
  change (∑ a, q a * moment ell (infl sigma t Z) a) = _
  rw [PisotSpec.NoRealTrap.moment_infl len t closed q]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  let B := sigma.mat^t
  let v : Fin n → ℤ := B *ᵥ Pi.single a 1
  have bd : (B.det : ℝ) ≠ 0 := by
    dsimp [B]
    rw [det_pow]
    exact_mod_cast pow_ne_zero _ det
  have e : ∑ i : Fin n, v i • (B.adjugate *ᵥ Pi.single i 1) = B.adjugate *ᵥ v := by
    ext i
    simp [Matrix.mulVec, dotProduct, mul_comm]
  have read : ∑ i : Fin n, lift (B.adjugate *ᵥ Pi.single i 1) * v i =
      B.det * lift (Pi.single a 1) := by
    have h := congrArg lift e
    rw [map_sum, show B.adjugate *ᵥ v = B.det • (Pi.single a 1 : Fin n → ℤ) by
      dsimp [v]
      rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec],
      map_zsmul, zsmul_eq_mul] at h
    calc
      _ = ∑ i, lift (v i • (B.adjugate *ᵥ Pi.single i 1)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_zsmul]
        change _ = v i * _
        exact mul_comm _ _
      _ = _ := h
  change (∑ i, ((lift (B.adjugate *ᵥ Pi.single i 1) : ℝ) / (B.det : ℝ)) * (v i : ℝ)) = _
  simp_rw [div_mul_eq_mul_div]
  rw [← Finset.sum_div]
  have castRead : (∑ i, (lift (B.adjugate *ᵥ Pi.single i 1) : ℝ) * (v i : ℝ)) =
      (B.det : ℝ) * (lift (Pi.single a 1) : ℝ) := by exact_mod_cast read
  rw [castRead, mul_div_cancel_left₀ _ bd]

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
