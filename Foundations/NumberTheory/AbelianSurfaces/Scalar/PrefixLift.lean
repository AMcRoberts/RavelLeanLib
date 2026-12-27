/- Ravel Project, various models
The full indexed transfer on the corrected offset, including the
coincidence exits. The correction is the literal prefix difference. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.JointPrefixGap
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open PisotSpec PisotSpec.Subst PisotSpec.AdelicSadic Matrix Betti CategoryTheory AlgebraicGeometry
open PisotSpec.ExposedPairExclusion PisotSpec.ResetBranching PisotSpec.NonunitReturnSeparation
open PisotSpec.OrderedResidueSupport Foundations.Substitutions.Model PisotMassGap
open PairedOccurrenceEnumeration
open scoped CategoryTheory.MonObj
noncomputable section
variable {n p : ℕ} [Fact p.Prime] {F : AdelicSadic.Family n}
namespace LatticePool
variable (P : LatticePool F) (a : F.ι)
local notation "C" => P.packet a
local notation "V" => Fin n → ℤ
local notation "E" => (ℕ × ℕ) × PairState (Fin n) ℝ

def prefixDifference (i : P.Node) (jk : ℕ × ℕ) : V :=
  cut ((F.subst a).img i.val.1) jk.1 - cut ((F.subst a).img i.val.2.1) jk.2

theorem indexed_offset (i : P.Node) (e : E) (he : e ∈ (C).children i) :
    P.offset ((C).target i e.1) + P.prefixDifference a i e.1 = F.mat *ᵥ P.offset i := by
  obtain ⟨⟨j,k⟩,t⟩ := e
  have law := legal_child_separation (C).system ((C).state i) t j k
    ((mem_children_iff _ _ _ _ _).mp he).1
  have target : ((C).target i (j,k)).val.2.2 = separation t :=
    (congrArg PairState.minusLeft ((C).child_normalises i ((j,k),t) he)).symm
  have scale := length_pow (F.lengths a) 1 (P.offset i)
  rw [F.same_mat,pow_one,pow_one,show observedLength F.ell (P.offset i) = i.val.2.2
    from (P.valid _ i.property).2.choose_spec] at scale
  apply sub_eq_zero.mp
  apply length_faithful F a
  change observedLength F.ell
    (P.offset ((C).target i (j,k)) + P.prefixDifference a i (j,k) - F.mat *ᵥ P.offset i) = 0
  rw [length_sub,length_add,scale,show observedLength F.ell (P.offset ((C).target i (j,k))) =
    ((C).target i (j,k)).val.2.2 from (P.valid _ ((C).target i (j,k)).property).2.choose_spec,target,law,
    prefixDifference,length_sub,← pos_cut,← pos_cut]
  simp only [packet,data,place,separation,sub_zero,prefixOffset_eq]
  ring

def correctedTransfer (f : P.Node → (V) → ℝ) (i : P.Node) (z : V) : ℝ :=
  ((C).children i |>.map fun e =>
    (C).mass ((C).target i e.1) *
    f ((C).target i e.1) (F.mat *ᵥ z + P.prefixDifference a i e.1)).sum /
      ((C).system.beta * (C).mass i)

theorem pullback_transfer (g : (V) → ℝ) (i : P.Node) (z : V) :
    P.correctedTransfer a (fun j u => g (P.offset j + u)) i z =
      g (F.mat *ᵥ (P.offset i + z)) := by
  have den := mul_pos (zero_lt_one.trans_le (C).one_le_beta) ((C).mass_positive i)
  unfold correctedTransfer
  rw [div_eq_iff den.ne',mul_comm (g _),← (C).overlap_partition i,CompletePacket.targets,
    List.map_map,← List.sum_map_mul_right]
  congr 1
  apply List.map_congr_left
  intro e he
  simp only [Function.comp_apply]
  rw [mulVec_add,← P.indexed_offset a i e he,add_assoc,
    add_comm (P.prefixDifference a i e.1)]

def sweep : List F.ι → (P.Node → (V) → ℝ) → P.Node → (V) → ℝ
  | [],f => f
  | a::w,f => P.correctedTransfer a (sweep w f)

theorem pullback_sweep (w : List F.ι) (g : (V) → ℝ) :
    P.sweep w (fun j u => g (P.offset j + u)) =
      fun i z => g (F.mat^w.length *ᵥ (P.offset i + z)) := by
  induction w with
  | nil => simp [sweep]
  | cons a w ih =>
    rw [sweep,ih]
    funext i z
    have step := P.pullback_transfer a (fun v => g (F.mat^w.length *ᵥ v)) i z
    simpa only [List.length_cons,pow_succ,mulVec_mulVec] using step

theorem at_exit (i : P.Node) (e : E) (he : e ∈ (C).children i)
    (coin : (C).coincidence ((C).target i e.1) = true) :
    P.prefixDifference a i e.1 = F.mat *ᵥ P.offset i := by
  have c : coincident ((C).target i e.1).val := by
    by_contra no
    exact Bool.false_ne_true (((P.nc a _).mpr no).symm.trans coin)
  have z : P.offset ((C).target i e.1) = 0 :=
    P.offset_eq _ _ (by rw [c.2];simp [observedLength])
  simpa only [z,zero_add] using P.indexed_offset a i e he

variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
  (d : FirstLevel A p)
theorem arithmetic_sweep (b : Fin n) (s : ℕ) (c : ℤ_[p])
    (scale : (F.mat.det : ℤ_[p])*c = (p:ℤ_[p])^s)
    (m l : ℕ) (u : Index → Integral A p)
    (g : orbitQuotient A d.basis (principalFrame A d.basis) m → ℝ) (w : List F.ι) :
    P.sweep w (fun i z => g (positionPhase A d u (F.subst a) b s c m 0
      (l+w.length) (P.offset i + z))) =
      fun i z => g (positionPhase A d u (F.subst a) b s c m 0 l (P.offset i + z)) := by
  rw [P.pullback_sweep w (fun v => g (positionPhase A d u (F.subst a) b s c m 0 (l+w.length) v))]
  funext i z
  have eq := residue_transport A d u (F.subst a) b s c (by rw [F.same_mat]; exact scale)
    m l w.length (diagonal (F.subst a).mat (P.offset i + z))
  rw [act_diag,read_diag,read_diag] at eq
  rw [← F.same_mat a]
  exact congrArg g eq

/-- For a fixed source and target all indexed edges have this same
correction. The matrix entry retains their multiplicity. -/
def correction (i j : P.Node) : V := F.mat *ᵥ P.offset i - P.offset j

theorem correction_indexed (i : P.Node) (e : E) (he : e ∈ (C).children i) :
    P.correction i ((C).target i e.1) = P.prefixDifference a i e.1 := by
  rw [correction,← P.indexed_offset a i e he,add_sub_cancel_left]

def liveTransfer (f : (C).NC → (V) → ℝ) (i : (C).NC) (z : V) : ℝ :=
  ∑ j : (C).NC, (C).neutralSurvival i j *
    f j (F.mat *ᵥ z + P.correction i.val j.val)

theorem live_sweep (g : (V) → ℝ) (k : ℕ) :
    (P.liveTransfer a)^[k] (fun i u => g (P.offset i.val + u)) =
      fun i z => (C).ncKernel.survival () k i *
        g (F.mat^k *ᵥ (P.offset i.val + z)) := by
  induction k with
  | zero => simp [Foundations.Substitutions.Dynamics.SurvivalMass.Kernel.survival]
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih]
    funext i z
    change (∑ j : (C).NC, (C).neutralSurvival i j *
      ((C).ncKernel.survival () k j *
        g (F.mat^k *ᵥ (P.offset j.val + (F.mat *ᵥ z + P.correction i.val j.val))))) =
      (∑ j : (C).NC, (C).neutralSurvival i j * (C).ncKernel.survival () k j) *
        g (F.mat^(k+1) *ᵥ (P.offset i.val + z))
    rw [Finset.sum_mul,pow_succ,← mulVec_mulVec,mulVec_add F.mat]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e : P.offset j.val + (F.mat *ᵥ z + P.correction i.val j.val) =
        F.mat *ᵥ P.offset i.val + F.mat *ᵥ z := by unfold correction; abel
    rw [e,mul_assoc]

/-- Exact first-entry split. Each difference of successive survival
weights is the probability of the first coincidence at that step. -/
theorem first_entry_split (g : (V) → ℝ) (k : ℕ) (i : (C).NC) (z : V) :
    P.sweep (List.replicate k a) (fun j u => g (P.offset j + u)) i.val z -
      (P.liveTransfer a)^[k] (fun j u => g (P.offset j.val + u)) i z =
    ∑ t ∈ Finset.range k, ((C).ncKernel.survival () t i -
      (C).ncKernel.survival () (t+1) i) * g (F.mat^k *ᵥ (P.offset i.val + z)) := by
  rw [P.pullback_sweep,P.live_sweep]
  simp only [List.length_replicate]
  rw [← Finset.sum_mul,Finset.sum_range_sub' (fun t => (C).ncKernel.survival () t i),
    sub_mul,Foundations.Substitutions.Dynamics.SurvivalMass.Kernel.survival,one_mul]

/-- Even the corrected, path-dependent observable has summably small
aggregate energy on surviving histories, with all classes counted. -/
theorem lifted_decay [Nonempty (C).NC] (hn : 2 ≤ n) :
    ∃ M D : ℕ, 0 < D ∧ ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ m ≥ M, ∀ k : ℕ,
      letI := @Fintype.ofFinite (lost A d m k) (lost_finite A d m k)
      ∀ g : lost A d m k → (V) → ℝ, (∀ x v, 0 ≤ g x v ∧ g x v ≤ 1) →
        ∑ x, P.defect a (fun i =>
          (P.liveTransfer a)^[D*k] (fun j u => g x (P.offset j.val + u)) i 0) ≤
          Fintype.card (C).NC * ρ^k := by
  obtain ⟨M,r,_,growth⟩ := exact_growth A d
  have cap := (exponent_balance A d M r growth).2.2
  obtain ⟨D,hD,q,lo,lt,block⟩ := native_block P a hn p (Fact.out : p.Prime).one_lt
  refine ⟨M,D,hD,(p:ℝ)^15*q^2,by positivity,lt,fun m hm k => ?_⟩
  let := @Fintype.ofFinite (lost A d m k) (lost_finite A d m k)
  intro g hg
  have cost (x : lost A d m k) : P.defect a (fun i =>
      (P.liveTransfer a)^[D*k] (fun j u => g x (P.offset j.val + u)) i 0) ≤
      Fintype.card (C).NC * (q^k)^2 := by
    rw [P.live_sweep]
    apply bounded_defect
    intro i
    have h := (C).ncKernel.survival_nonneg () (D*k) i
    exact ⟨mul_nonneg h (hg _ _).1,(mul_le_of_le_one_right h (hg _ _).2).trans (block k i)⟩
  have le := Finset.sum_le_sum (s:=Finset.univ) fun x _ => cost x
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,
    show Nat.card (lost A d m k) = p^(r*k) from growth m hm k,Nat.cast_pow] at le
  refine le.trans ?_
  calc
    _ ≤ (p:ℝ)^(15*k) * (Fintype.card (C).NC * (q^k)^2) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀
        (by exact_mod_cast (Fact.out : p.Prime).one_lt.le) (Nat.mul_le_mul_right k cap)) (by positivity)
    _ = _ := by rw [mul_pow,pow_mul,show (q^k)^2 = (q^2)^k by rw [← pow_mul,← pow_mul,Nat.mul_comm k 2]]; ring

theorem lifted_summability [Nonempty (C).NC] (hn : 2 ≤ n) :
    ∃ M D : ℕ, 0 < D ∧ ∀ m ≥ M,
      ∀ g : ∀ k : ℕ, lost A d m k → (V) → ℝ,
      (∀ k x v, 0 ≤ g k x v ∧ g k x v ≤ 1) →
      Summable (fun k : ℕ =>
        letI := @Fintype.ofFinite (lost A d m k) (lost_finite A d m k)
        ∑ x, P.defect a (fun i =>
          (P.liveTransfer a)^[D*k] (fun j u => g k x (P.offset j.val + u)) i 0)) := by
  obtain ⟨M,D,hD,ρ,lo,lt,bound⟩ := P.lifted_decay a A d hn
  refine ⟨M,D,hD,fun m hm g hg => ?_⟩
  apply ((summable_geometric_of_lt_one lo lt).mul_left (Fintype.card (C).NC : ℝ)).of_norm_bounded
  intro k
  rw [Real.norm_eq_abs,abs_of_nonneg]
  · exact bound m hm k (g k) (hg k)
  · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
end LatticePool
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
