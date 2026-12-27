import Foundations.Substitutions.Dynamics.BalanceSpectrum
import Foundations.Substitutions.Model.NeutralZeroGap

/-! The native overlap packet for a one-ghost substitution.
The empty unmatched packet is included in the arithmetic test. -/
namespace PisotSpec.BalanceRigidity
open Subst SplitSlow OverlapCoincidence Polynomial WedgeRigidity
open Foundations.Substitutions.Model Foundations.Substitutions.Model.PisotMassGap
open PairedOccurrenceEnumeration

variable {n : ℕ} {σ : Subst n} {β : ℝ} {ℓ : Fin n → ℝ}

theorem packet_access_iff (one : 1 ≤ β)
    (fin : {o : Overlap n | σ.RealOverlap β ℓ o}.Finite)
    (len : σ.LengthVec β ℓ) :
    let _ := nodeFintype fin
    let _ := Classical.decEq (Node σ β ℓ)
    let C := packet one fin len
    (∀ i : C.NC, C.ReachesCoincidence i) ↔ TrapFree σ β ℓ := by
  classical
  let _ := nodeFintype fin
  let _ := Classical.decEq (Node σ β ℓ)
  let C := packet one fin len
  refine ⟨?_,access one fin len⟩
  intro paths T tr o ho real
  have child (i : Node σ β ℓ) (e) (he : e ∈ C.children i) :
      σ.IsChild β ℓ i.val (C.target i e.1).val := by
    have eq : (e.2.plusLabel,e.2.minusLabel,separation e.2) = (C.target i e.1).val :=
      place_injective (C.child_normalises i e he)
    rw [← eq]
    exact child_of_mem he
  have impossible (i : C.NC) (path : C.ReachesCoincidence i) : i.val.val ∈ T → False := by
    induction path with
    | exit i e he hc =>
      intro hi
      exact tr.noncoin _ (tr.closed _ hi _ (child _ e he)) ((coincidence_iff one fin len _).mp hc)
    | step i j e he ht _ ih =>
      intro hi
      apply ih
      rw [← ht]
      exact tr.closed _ hi _ (child _ e he)
  let a : Node σ β ℓ := ⟨o,real⟩
  have bad : C.coincidence a = false := by
    rw [Bool.eq_false_iff]
    exact fun h => tr.noncoin o ho ((coincidence_iff one fin len a).mp h)
  exact impossible ⟨a,bad⟩ (paths _) ho

theorem packet_charpoly_test {Label V : Type*} [DecidableEq Label] [Fintype V] [DecidableEq V]
    (C : CompletePacket Label V ℝ) :
    C.ncCountMatrix.charpoly.eval C.system.beta ≠ 0 ↔ ∀ i : C.NC, C.ReachesCoincidence i := by
  cases isEmpty_or_nonempty C.NC with
  | inr h => exact C.neutral_charpoly_nonzero_iff_all_reach
  | inl h =>
    constructor
    · exact fun _ i => isEmptyElim i
    · intro _
      rw [Matrix.eval_charpoly, Matrix.det_isEmpty]
      exact one_ne_zero

variable {p : ℕ} {sigma : Subst (p+1)} {ell : Fin (p+1) → ℝ}

noncomputable def countsZ {Label V : Type*} [DecidableEq Label] [Fintype V] [DecidableEq V]
    (C : CompletePacket Label V ℝ) : Matrix C.NC C.NC ℤ :=
  fun i j => (C.countMatrix i.val j.val : ℤ)

theorem charpoly_factor_test (pisot : IsPisotPoly sigma.mat.charpoly β)
    {q : ℤ[X]} (fac : sigma.mat.charpoly = X * q) (nz : q.coeff 0 ≠ 0)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℤ) :
    (M.map (Int.castRingHom ℝ)).charpoly.eval β = 0 ↔
      q.map (Int.castRingHom ℚ) ∣ M.charpoly.map (Int.castRingHom ℚ) := by
  obtain ⟨mon,_,irr,root⟩ := pisot_q_data pisot fac nz
  have cast (f : ℤ[X]) :
      aeval β (f.map (Int.castRingHom ℚ)) = (f.map (Int.castRingHom ℝ)).eval β := by
    rw [aeval_def, ← eval_map, Polynomial.map_map,
      RingHom.ext_int ((algebraMap ℚ ℝ).comp (Int.castRingHom ℚ)) (Int.castRingHom ℝ)]
  have r := (cast q).trans root
  have minimal := minpoly.eq_of_irreducible_of_monic irr r (mon.map _)
  rw [Matrix.charpoly_map,← cast, minimal]
  constructor
  · exact minpoly.dvd ℚ β
  · rintro ⟨f,h⟩
    rw [h,map_mul,minpoly.aeval,zero_mul]

theorem one_ghost_gap_iff (pisot : IsPisotPoly sigma.mat.charpoly β)
    (len : sigma.LengthVec β ell) {q : ℤ[X]}
    (fac : sigma.mat.charpoly = X * q) (nz : q.coeff 0 ≠ 0) :
    let fin := realized_finite pisot len
    let _ := nodeFintype fin
    let _ := Classical.decEq (Node sigma β ell)
    let C := packet pisot.2.1.le fin len
    TrapFree sigma β ell ↔ ¬ q.map (Int.castRingHom ℚ) ∣
      (countsZ C).charpoly.map (Int.castRingHom ℚ) := by
  intro fin
  let _ := nodeFintype fin
  let _ := Classical.decEq (Node sigma β ell)
  let C := packet pisot.2.1.le fin len
  have e : (countsZ C).map (Int.castRingHom ℝ) = C.ncCountMatrix := by
    ext i j
    simp [countsZ,CompletePacket.ncCountMatrix]
  exact (packet_access_iff pisot.2.1.le fin len).symm.trans
    ((packet_charpoly_test C).symm.trans (not_congr (by
      rw [← e]
      exact charpoly_factor_test pisot fac nz _)))

/-- The arithmetic test uses ordinary integer divisibility, including
when q has non-unit constant term or the unmatched packet is empty. -/
theorem one_ghost_integral_iff (pisot : IsPisotPoly sigma.mat.charpoly β)
    (len : sigma.LengthVec β ell) {q : ℤ[X]}
    (fac : sigma.mat.charpoly = X * q) (nz : q.coeff 0 ≠ 0) :
    let fin := realized_finite pisot len
    let _ := nodeFintype fin
    let _ := Classical.decEq (Node sigma β ell)
    let C := packet pisot.2.1.le fin len
    TrapFree sigma β ell ↔ ¬ q ∣ (countsZ C).charpoly := by
  intro fin
  let _ := nodeFintype fin
  let _ := Classical.decEq (Node sigma β ell)
  let C := packet pisot.2.1.le fin len
  have qm := (pisot_q_data pisot fac nz).1
  refine (one_ghost_gap_iff pisot len fac nz).trans (not_congr ?_)
  rw [← algebraMap_int_eq]
  exact (countsZ C).charpoly_monic.dvd_iff_fraction_map_dvd_fraction_map qm

theorem detects_mod_prime (f q : ℤ[X]) (qm : q.Monic) :
    (¬ q ∣ f) ↔ ∃ r : ℕ, r.Prime ∧
      ¬ q.map (Int.castRingHom (ZMod r)) ∣ f.map (Int.castRingHom (ZMod r)) := by
  constructor
  · intro h
    have rem := mt (modByMonic_eq_zero_iff_dvd qm).mp h
    obtain ⟨i,hi⟩ : ∃ i, (f %ₘ q).coeff i ≠ 0 := by
      by_contra! all
      exact rem (by ext i; rw [all,coeff_zero])
    obtain ⟨r,big,prime⟩ := Nat.exists_infinite_primes ((f %ₘ q).coeff i).natAbs.succ
    refine ⟨r,prime,fun div => ?_⟩
    have e := (modByMonic_eq_zero_iff_dvd (qm.map (Int.castRingHom (ZMod r)))).mpr div
    rw [← map_modByMonic _ qm] at e
    have z := congrArg (fun g : (ZMod r)[X] => g.coeff i) e
    simp only [coeff_map,Int.coe_castRingHom,coeff_zero] at z
    have d := Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp z)
    rw [Int.natAbs_natCast] at d
    exact (Nat.le_of_dvd (Int.natAbs_pos.mpr hi) d).not_gt big
  · rintro ⟨r,_,h⟩ ⟨t,rfl⟩
    exact h (by rw [Polynomial.map_mul]; exact dvd_mul_right _ _)

/-- One prime witnessing nondivisibility suffices. The converse chooses
a prime larger than a nonzero coefficient of the integer remainder. -/
theorem one_ghost_modular_iff (pisot : IsPisotPoly sigma.mat.charpoly β)
    (len : sigma.LengthVec β ell) {q : ℤ[X]}
    (fac : sigma.mat.charpoly = X * q) (nz : q.coeff 0 ≠ 0) :
    let fin := realized_finite pisot len
    let _ := nodeFintype fin
    let _ := Classical.decEq (Node sigma β ell)
    let C := packet pisot.2.1.le fin len
    TrapFree sigma β ell ↔ ∃ r : ℕ, r.Prime ∧
      ¬ q.map (Int.castRingHom (ZMod r)) ∣
        ((countsZ C).map (Int.castRingHom (ZMod r))).charpoly := by
  intro fin
  let _ := nodeFintype fin
  let _ := Classical.decEq (Node sigma β ell)
  let C := packet pisot.2.1.le fin len
  simp only [Matrix.charpoly_map]
  exact (one_ghost_integral_iff pisot len fac nz).trans
    (detects_mod_prime _ _ (pisot_q_data pisot fac nz).1)

/-- The native packet needs escape only on states with displaced starts.
A closed class in this packet consists entirely of realized overlaps. -/
theorem one_ghost_displaced_iff (hp : 2 ≤ p) (pisot : IsPisotPoly sigma.mat.charpoly β)
    (len : sigma.LengthVec β ell) {q : ℤ[X]}
    (fac : sigma.mat.charpoly = X * q) (nz : q.coeff 0 ≠ 0) :
    let fin := realized_finite pisot len
    let _ := nodeFintype fin
    let _ := Classical.decEq (Node sigma β ell)
    let C := packet pisot.2.1.le fin len
    TrapFree sigma β ell ↔ ∀ i : C.NC, i.val.val.2.2 ≠ 0 → C.ReachesCoincidence i := by
  classical
  intro fin
  let _ := nodeFintype fin
  let _ := Classical.decEq (Node sigma β ell)
  let C := packet pisot.2.1.le fin len
  refine (packet_access_iff pisot.2.1.le fin len).symm.trans ?_
  refine ⟨fun all i _ => all i,fun paths => ?_⟩
  by_contra missing
  obtain ⟨S,hn,closed⟩ := C.closed_nc_iff_not_all_reach.mpr missing
  let T := S.image (fun i => i.val.val)
  have tr : sigma.IsTrapSet β ell T := by
    constructor
    · intro o ho
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ho
      exact real_overlap i.val.property
    · intro o ho
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ho
      intro eq
      have e : C.coincidence i.val = true := (coincidence_iff pisot.2.1.le fin len i.val).mpr eq
      exact Bool.false_ne_true (i.property.symm.trans e)
    · intro o ho c step
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ho
      obtain ⟨e,he,eq⟩ := mem_of_child step
      obtain ⟨j,hj,ej⟩ := closed i hi e he
      refine Finset.mem_image.mpr ⟨j,hj,place_injective ?_⟩
      have h : normalise e.2 = place (C.target i.val e.1).val :=
        C.child_normalises i.val e he
      rw [ej] at h
      exact h.symm.trans eq
  obtain ⟨o,ho,off⟩ := missed_offset hp pisot len fac nz (hn.image _) tr
  obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp ho
  have no (j : C.NC) (path : C.ReachesCoincidence j) : j ∈ S → False := by
    induction path with
    | exit j e he hc =>
      intro hj
      obtain ⟨k,_,hk⟩ := closed j hj e he
      rw [hk,k.property] at hc
      cases hc
    | step j k e he ht _ ih =>
      intro hj
      obtain ⟨r,hr,er⟩ := closed j hj e he
      exact ih ((show r = k from Subtype.ext (er.symm.trans ht)) ▸ hr)
  exact no i (paths i (by rw [eq];exact off)) hi

/-- Access supplies a positive explicit lower bound for the
ground energy of the actual packet. The empty case needs no eigenvalue. -/
theorem ground_bound_of_access {Label V : Type*}
    [DecidableEq Label] [Fintype V] [DecidableEq V]
    (C : CompletePacket Label V ℝ) [Nonempty C.NC]
    (paths : ∀ i : C.NC, C.ReachesCoincidence i) :
    let b := C.system.beta
    let d := Fintype.card C.NC
    let g := (C.ncCountMatrix.charpoly.eval b / b^d)^2 /
      (1+C.neutralH.trace)^(d-1)
    0 < g ∧ g ≤ C.neutralGroundEnergy := by
  intro b d g
  have hb : 0 < b := zero_lt_one.trans_le C.one_le_beta
  have hn := C.neutral_charpoly_nonzero_iff_all_reach.mpr paths
  have ht : 0 ≤ C.neutralH.trace := (C.neutral_posDef_of_all_reach paths).posSemidef.trace_nonneg
  have det : C.neutralH.det = (C.ncCountMatrix.charpoly.eval b / b^d)^2 :=
    neutral_det_certificate b hb.ne' (fun i : C.NC => C.mass i.val) (fun i => (C.mass_positive i.val).ne') C.ncCountMatrix
  unfold g
  refine ⟨?_,?_⟩
  · exact div_pos (sq_pos_of_ne_zero (div_ne_zero hn (pow_pos hb d).ne'))
      (pow_pos (add_pos_of_pos_of_nonneg one_pos ht) _)
  · rw [← det]
    exact C.neutral_ground_det_trace_bound

theorem modular_certificate_gap (pisot : IsPisotPoly sigma.mat.charpoly β)
    (len : sigma.LengthVec β ell) {q : ℤ[X]}
    (fac : sigma.mat.charpoly = X * q) (nz : q.coeff 0 ≠ 0) :
    let fin := realized_finite pisot len
    let _ := nodeFintype fin
    let _ := Classical.decEq (Node sigma β ell)
    let C := packet pisot.2.1.le fin len
    ∀ r : ℕ, r.Prime → (¬ q.map (Int.castRingHom (ZMod r)) ∣
      ((countsZ C).map (Int.castRingHom (ZMod r))).charpoly) →
      TrapFree sigma β ell ∧ C.neutralH.PosDef ∧
      (∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < β ∧ ∀ (μ : ℂ) (f : C.NC → ℂ), f ≠ 0 →
        (∀ i, ∑ j, (C.ncCountMatrix i j : ℂ) * f j = μ * f i) → ‖μ‖ ≤ ρ) ∧
      ∀ [Nonempty C.NC],
        let d := Fintype.card C.NC
        let g := (C.ncCountMatrix.charpoly.eval β / β^d)^2 /
          (1+C.neutralH.trace)^(d-1)
        0 < g ∧ g ≤ C.neutralGroundEnergy ∧ (0 < massGap C ↔ velocity C ≠ 0) := by
  intro fin
  let _ := nodeFintype fin
  let _ := Classical.decEq (Node sigma β ell)
  let C := packet pisot.2.1.le fin len
  intro _ _ _ r pr ok
  have tf := (one_ghost_modular_iff pisot len fac nz).mpr ⟨r,pr,ok⟩
  have paths := access pisot.2.1.le fin len tf
  refine ⟨tf,C.neutral_posDef_iff_charpoly_nonzero.mpr ((packet_charpoly_test C).mpr paths),
    transfer_radius C paths,?_⟩
  intro inst
  obtain ⟨pos,bound⟩ := ground_bound_of_access C paths
  exact ⟨pos,bound,massGap_pos_iff C paths⟩


/-- Direct reverse implication for the native Hamiltonian. No singularity,
splitting, nonempty-state or velocity hypothesis is needed. -/
theorem trapFree_iff_positive_definite (pisot : IsPisotPoly σ.mat.charpoly β)
    (len : σ.LengthVec β ℓ) :
    let fin := realized_finite pisot len
    let _ := nodeFintype fin
    let _ := Classical.decEq (Node σ β ℓ)
    let C := packet pisot.2.1.le fin len
    TrapFree σ β ℓ ↔ C.neutralH.PosDef := by
  intro fin
  let _ := nodeFintype fin
  let _ := Classical.decEq (Node σ β ℓ)
  let C := packet pisot.2.1.le fin len
  exact (packet_access_iff pisot.2.1.le fin len).symm.trans
    ((packet_charpoly_test C).symm.trans C.neutral_posDef_iff_charpoly_nonzero.symm)

/-- The ground energy is the correct quantity for the equivalence.
Dividing by the squared velocity is unnecessary. -/
theorem trapFree_iff_ground_positive (pisot : IsPisotPoly σ.mat.charpoly β)
    (len : σ.LengthVec β ℓ) :
    let fin := realized_finite pisot len
    let _ := nodeFintype fin
    let _ := Classical.decEq (Node σ β ℓ)
    let C := packet pisot.2.1.le fin len
    ∀ [Nonempty C.NC], TrapFree σ β ℓ ↔ 0 < C.neutralGroundEnergy := by
  intro fin
  let _ := nodeFintype fin
  let _ := Classical.decEq (Node σ β ℓ)
  let C := packet pisot.2.1.le fin len
  intro _ _ _ inst
  exact (packet_access_iff pisot.2.1.le fin len).symm.trans
    C.neutral_ground_positive_iff_access.symm

open Matrix

/-- The original lattice splits integrally. The numerator of its ghost
projector has content exactly |q(0)|, including at the nonunit primes. -/
theorem ghost_numerator (D : SplitData sigma) {q : ℤ[X]}
    (fac : sigma.mat.charpoly = X * q) (nz : q.coeff 0 ≠ 0) :
    ∃ G ψ : Fin (p+1) → ℤ, ψ ⬝ᵥ G = 1 ∧
      aeval sigma.mat q = q.coeff 0 • Matrix.vecMulVec G ψ ∧
      ∀ d : ℤ, (∀ i j, d ∣ aeval sigma.mat q i j) ↔ d ∣ q.coeff 0 := by
  obtain ⟨G,ψ,out,one,_,mg⟩ := split_outer_pure D fac nz
  have mp : sigma.mat * D.P = sigma.mat := by
    have h := congrArg (fun A => sigma.mat * A) out
    simp only [Matrix.mul_sub,Matrix.mul_one,Matrix.mul_vecMulVec,mg,
      show Matrix.vecMulVec (0 : Fin (p+1) → ℤ) ψ = 0 by ext; simp [Matrix.vecMulVec]] at h
    exact (sub_eq_zero.mp h).symm
  have e := (D.q0_peaks (k := 1) (by rw [pow_one]; exact fac) nz).2.1
  rw [← Matrix.mul_assoc, ← aeval_mat_comm, Matrix.mul_assoc, mp,
    aeval_mat_comm] at e
  have pol := congrArg (aeval sigma.mat) (X_mul_divX_add q)
  rw [map_add,map_mul,aeval_X,aeval_C,Algebra.algebraMap_eq_smul_one] at pol
  have eq : aeval sigma.mat q = q.coeff 0 • Matrix.vecMulVec G ψ := by
    rw [← out, smul_sub, e, map_neg, Matrix.mul_neg, sub_neg_eq_add, add_comm (q.coeff 0 • (1 : Matrix (Fin (p+1)) (Fin (p+1)) ℤ))]
    exact pol.symm
  refine ⟨G,ψ,one,eq,fun d => ?_⟩
  rw [eq]
  constructor
  · intro h
    have a : ψ ⬝ᵥ ((q.coeff 0 • Matrix.vecMulVec G ψ) *ᵥ G) = q.coeff 0 := by
      rw [Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, op_smul_eq_smul, one, one_smul,
        dotProduct_smul, one, smul_eq_mul, mul_one]
    conv_rhs => rw [← a]
    apply Finset.dvd_sum
    intro i _
    apply dvd_mul_of_dvd_right
    simp only [Matrix.mulVec, dotProduct]
    apply Finset.dvd_sum
    intro j _
    exact dvd_mul_of_dvd_left (h i j) (G j)
  · intro h i j
    exact dvd_mul_of_dvd_left h _

/-- Exact reduction at every modulus, including every denominator prime.
Every two-by-two minor vanishes even away from those primes. -/
theorem ghost_residue (D : SplitData sigma) {q : ℤ[X]}
    (fac : sigma.mat.charpoly = X * q) (nz : q.coeff 0 ≠ 0) (r : ℕ) :
    let A := (aeval sigma.mat q).map (Int.castRingHom (ZMod r))
    (A = 0 ↔ (r : ℤ) ∣ q.coeff 0) ∧
      ∀ i j k l, A i k * A j l = A i l * A j k := by
  obtain ⟨G,ψ,_,eq,content⟩ := ghost_numerator D fac nz
  intro A
  constructor
  · rw [← content]
    constructor
    · intro h i j
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun (congrFun h i) j)
    · intro h
      ext i j
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (h i j)
  · intro i j k l
    simp [A,eq,Matrix.vecMulVec]
    ring

/-- Every stationary lift of a scaled arithmetic section is already
divisible by its scale on the original split lattice. This includes
charts whose arithmetic action is invertible only over the rationals. -/
theorem stationary_section_exact (D : SplitData sigma) {q : ℤ[X]}
    (fac : sigma.mat.charpoly = X * q) (nz : q.coeff 0 ≠ 0)
    {m : ℕ} (B : Matrix (Fin m) (Fin m) ℤ) (hb : B.det ≠ 0)
    (S R : Matrix (Fin (p+1)) (Fin m) ℤ) (d : ℤ)
    (stationary : sigma.mat * S = S * B)
    (chart : D.P * S = d • (D.P * R)) :
    S = d • (D.P * R) ∧ ∀ r : ℕ, (r : ℤ) ∣ d →
      S.map (Int.castRingHom (ZMod r)) = 0 := by
  obtain ⟨G,ψ,out,_,pm,_⟩ := split_outer_pure D fac nz
  have kill : (1 - D.P) * sigma.mat = 0 := by
    rw [out, vecMulVec_mul, pm]
    ext
    simp [vecMulVec]
  have h : ((1 - D.P) * S) * B = 0 := by
    rw [Matrix.mul_assoc, ← stationary, ← Matrix.mul_assoc, kill, Matrix.zero_mul]
  have a := congrArg (fun X => X * B.adjugate) h
  simp only [Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one,
    Matrix.zero_mul] at a
  have z : (1 - D.P) * S = 0 := by
    ext i j
    have b := congrFun (congrFun a i) j
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at b
    exact (mul_eq_zero.mp b).resolve_left hb
  rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero, chart] at z
  refine ⟨z, fun r hr => ?_⟩
  rw [z]
  ext i j
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    (dvd_mul_of_dvd_left hr ((D.P * R) i j))


open SupportGeometry SkewRigidity HeightDerivative TileChains NonunitReturnSeparation
  OrderedSourceRefinement SlowSpan UnmatchedDecay RecurrentLoops LongLoops NoRealTrap

private theorem first_moment_step (len : σ.LengthVec β ℓ) (s F : Lau n) (d k : ℕ)
    (hs : ∀ i < d, taylorCoeff ℓ i s = 0)
    (hF : ∀ i < k, taylorCoeff ℓ i F = 0) :
    (∀ i < k+d, taylorCoeff ℓ i (s * mu σ 1 F) = 0) ∧
    taylorCoeff ℓ (k+d) (s * mu σ 1 F) =
      taylorCoeff ℓ d s * (β^k * taylorCoeff ℓ k F) := by
  have vanish (i j : ℕ) (h : j < d ∨ i-j < k) :
      taylorCoeff ℓ j s * taylorCoeff ℓ (i-j) (mu σ 1 F) = 0 := by
    rcases h with h|h
    · rw [hs j h,zero_mul]
    · rw [taylorCoeff_mu_one len,hF _ h,mul_zero,mul_zero]
  constructor
  · intro i hi
    rw [taylorCoeff_mul]
    exact Finset.sum_eq_zero fun j hj => vanish i j (by
      simp only [Finset.mem_range] at hj
      omega)
  · rw [taylorCoeff_mul, Finset.sum_eq_single d]
    · rw [Nat.add_sub_cancel,taylorCoeff_mu_one len]
    · intro j hj ne
      simp only [Finset.mem_range] at hj
      exact vanish _ _ (by omega)
    · simp

/-- For the same terminal ghost and transfer energy, the first nonzero
Taylor coefficient in positions scaled by β⁻ᵐ moves to order m*d.
Each step multiplies it by a / β^((m+1)*d). -/
theorem ghost_critical_moments (hp : 2 ≤ p) (pisot : IsPisotPoly sigma.mat.charpoly β)
    (len : sigma.LengthVec β ell) (Dsp : SplitData sigma) {q : ℤ[X]}
    (fac : sigma.mat.charpoly = X * q) (nz : q.coeff 0 ≠ 0)
    (D : AllPTrapData sigma β ell Dsp q) :
    ∃ (H : Lau (p+1)) (C : ℝ), aug H ≠ 0 ∧
      let d := ordEll (zero_lt_one.trans pisot.2.1) (ghostsDie_of_pisot pisot len) len Dsp D.fs D.hs
      let a := taylorCoeff ell d D.s
      0 < d ∧ a ≠ 0 ∧
      let F := fun m => muProd sigma D.s m * mu sigma m H
      let L := fun m => taylorCoeff ell (m*d) (F m) / (β^m)^(m*d)
      ∀ m : ℕ, (∀ i < m*d, taylorCoeff ell i (F m) = 0) ∧
        L m ≠ 0 ∧ L (m+1) = L m * (a / β^((m+1)*d)) ∧
        L m = (aug H : ℝ) * a^m / (β^d)^(∑ j ∈ Finset.range m, (j+1)) ∧
        (termConst β ell D.s D.hs H)⁻¹ * β^m ≤ l2Sq (F m) ∧ l2Sq (F m) ≤ C * β^m := by
  have hb := zero_lt_one.trans pisot.2.1
  have nil := ghostsDie_of_pisot pisot len
  obtain ⟨H,_,hH,B,h0,T,_,_,rest⟩ := ghost_balance_arity hp pisot len Dsp fac nz D
  obtain ⟨eq,⟨C,bd⟩,_⟩ := rest
  refine ⟨H,C,hH,?_⟩
  intro d a
  have ha : a ≠ 0 := taylorCoeff_ordEll_ne_zero hb nil len Dsp D.fs D.hs
  have hd : 0 < d := Nat.pos_of_ne_zero fun e =>
    ha (by unfold a; rw [e]; exact all_p_s_ev_zero pisot len Dsp D)
  refine ⟨hd, ha, ?_⟩
  intro F L
  have step (m : ℕ) : F (m+1) = D.s * mu sigma 1 (F m) := by
    unfold F
    rw [map_mul,mu_comp,← mul_assoc]
    congr 1
    unfold muProd
    rw [map_prod,Finset.prod_range_succ',mu_zero_level,mul_comm]
    simp_rw [mu_comp]
  have recu (m : ℕ) (h : ∀ i < m*d, taylorCoeff ell i (F m) = 0) :
      (∀ i < (m+1)*d, taylorCoeff ell i (F (m+1)) = 0) ∧
      L (m+1) = L m * (a / β^((m+1)*d)) := by
    obtain ⟨low,lead⟩ := first_moment_step len D.s (F m) d (m*d)
      (fun _ hi => taylorCoeff_lt_ordEll hb nil len Dsp D.fs D.hs hi) h
    constructor
    · rw [step,Nat.succ_mul]; exact low
    · unfold L a
      rw [step,Nat.succ_mul,lead,pow_succ,mul_pow,pow_add (β^m),pow_add β]
      field_simp
      ring
  have allm (m : ℕ) : (∀ i < m*d, taylorCoeff ell i (F m) = 0) ∧ L m ≠ 0 := by
    induction m with
    | zero =>
      refine ⟨by simp,?_⟩
      simp only [L,F,zero_mul,muProd,Finset.range_zero,Finset.prod_empty,one_mul,
        mu_zero_level,pow_zero,div_one,taylorCoeff_zero_idx,ev_one_eq_aug]
      exact_mod_cast hH
    | succ m ih =>
      obtain ⟨low,e⟩ := recu m ih.1
      exact ⟨low,e.symm ▸ mul_ne_zero ih.2 (div_ne_zero ha (by positivity))⟩
  intro m
  have formula (k : ℕ) : L k = (aug H : ℝ) * a^k / (β^d)^(∑ j ∈ Finset.range k, (j+1)) := by
    induction k with
    | zero => simp [L,F,muProd,mu_zero_level,taylorCoeff_zero_idx,ev_one_eq_aug]
    | succ k ih =>
      rw [(recu k (allm k).1).2,ih,Finset.sum_range_succ,pow_add (β^d),pow_succ a k,
        Nat.mul_comm (k+1) d,pow_mul,div_mul_div_comm,mul_assoc]
  refine ⟨(allm m).1,(allm m).2,(recu m (allm m).1).2,formula m,?_⟩
  have b := bd m
  rw [eq m] at b
  exact b

#print axioms trapFree_iff_positive_definite
#print axioms ghost_critical_moments
#print axioms stationary_section_exact
#print axioms ghost_numerator
#print axioms ghost_residue
#print axioms trapFree_iff_ground_positive
#print axioms one_ghost_displaced_iff
#print axioms one_ghost_integral_iff
#print axioms one_ghost_modular_iff
#print axioms modular_certificate_gap
end PisotSpec.BalanceRigidity
