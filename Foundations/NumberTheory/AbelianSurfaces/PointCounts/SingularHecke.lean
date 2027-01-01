import Foundations.Substitutions.Dynamics.SwapSeedStrongCoincidence
import Foundations.NumberTheory.AbelianSurfaces.PointCounts.GLOrbitTransport
import Foundations.NumberTheory.AbelianSurfaces.PointCounts.SingularIndex

/-! Actual Hecke sheet values, with the expected reading placed at a
distinguished extra address. The differences survive elimination of the
common component. The parabolic split is applied to the same indexed rows. -/
namespace Foundations.NumberTheory.AbelianSurfaces.PointCounts.GLOrbitTransport
open Scalar Scalar.Betti Scalar.Places Scalar.ArithmeticDiagram ATG LocalHecke
open NumberField IsDedekindDomain Matrix RamanujanBound.Statement
open PointCounts.GlobalGLn PointCounts.GlobalGLn.Challenge
open Foundations.Logic.Survival
open scoped Classical NumberField.AdeleRing
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {n N : ℕ} (F : Fin N → GL (Fin n) ℝ → integralLevelGL n → ℂ)
    (S : Finset (HeightOneSpectrum (𝓞 ℚ))) (α : HeightOneSpectrum (𝓞 ℚ) → Fin n → ℂ)

namespace HeckeConstraint
variable {S} (r : HeckeConstraint n S)

abbrev Sheet := Sheets (glK r.p n) (glHecke r.p n r.j)
local instance sheets : Fintype r.Sheet := localSheetsGLFintype r.p n r.j r.hj
def degree : ℕ := Fintype.card r.Sheet
theorem degree_pos : 0 < r.degree := Fintype.card_pos

def expected : ℂ := (√(r.p.asIdeal.absNorm : ℝ) : ℝ) ^ (r.j * (n-r.j)) *
    (∑ s ∈ Finset.univ.powersetCard r.j, ∏ i ∈ s, α r.p i)

def atSheet (j : Fin r.degree) : GL (Fin n) 𝔸[ℚ] :=
  r.g * matrixAt r.p (((Fintype.equivFin r.Sheet).symm j).out.val * glHecke r.p n r.j)

def reading (i : Fin N) : Option (Fin r.degree) → ℂ
  | none => r.expected α * adelicEv F r.g i / r.degree
  | some j => adelicEv F (r.atSheet j) i

theorem index_exact (i : Fin N) :
    heckeRowVec F S α r i =
      ∑ j : Fin r.degree, (r.reading F α i (some j) - r.reading F α i none) := by
  have nz : (r.degree : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr r.degree_pos.ne'
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    reading,mul_div_cancel₀ _ nz]
  let a : Fin r.degree := ⟨0,r.degree_pos⟩
  have h := HeckeCoincidence.strict_sum r.degree_pos (a,a)
    (fun e => r.reading F α i (some e.1))
  exact congrArg (fun z => z - r.expected α * adelicEv F r.g i) h

/-- Every directed swap is preserved when the uniform component is removed.
The permutation may exchange the predicted value with a measured sheet. -/
theorem swap_read (i : Fin N) (e : Equiv.Perm (Option (Fin r.degree))) :
    heckeRowVec F S α r i =
    ∑ j : Fin r.degree,
      (SingularIndex.Q (r.reading F α i ∘ e) (e.symm (some j)) -
       SingularIndex.Q (r.reading F α i ∘ e) (e.symm none)) := by
  rw [index_exact]
  apply Finset.sum_congr rfl
  intro j _
  rw [SingularIndex.Q_difference,Function.comp_apply,Function.comp_apply,
    e.apply_symm_apply,e.apply_symm_apply]

/-- The Hecke discrepancy is precisely one coordinate of the contrast.
Its scale counts every sheet and the one reference letter. -/
theorem contrast_exact (i : Fin N) (e : Equiv.Perm (Option (Fin r.degree))) :
    heckeRowVec F S α r i = -((r.degree : ℂ)+1) *
      SingularIndex.Q (r.reading F α i ∘ e) (e.symm none) := by
  let v := SingularIndex.Q (r.reading F α i)
  have zero : v none + ∑ j : Fin r.degree, v (some j) = 0 := by
    have h : ∑ a, v a = 0 := SingularIndex.total_zero _
    rw [Fintype.sum_option] at h
    exact h
  have sum : ∑ j : Fin r.degree, v (some j) = -v none := eq_neg_of_add_eq_zero_right zero
  rw [swap_read F α r i e]
  have fixed : SingularIndex.Q (r.reading F α i ∘ e) = v ∘ e :=
    SingularIndex.commute e (r.reading F α i)
  simp only [fixed,Function.comp_apply,e.apply_symm_apply,Finset.sum_sub_distrib,
    sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

/-- Realize the reference letter and every measured sheet on one literal
singular expansion. The injection is chosen once for the whole vector,
before a coordinate or a reading is inspected. -/
theorem indexed_row (a : Fin (r.degree+1)) (e : Equiv.Perm (Option (Fin r.degree)))
    (l : ℕ) :
    let d := r.degree+1
    let w := (SingularIndex.thue d).iter (l+2) a
    let code := finSuccEquiv r.degree
    ∃ E : Fin d ↪ Fin w.length, StrictMono E ∧
      (∀ j, (E j).val / d = j.val ∧ code (w.get (E j)) = e (code j)) ∧
      (∀ i, heckeRowVec F S α r i = -((r.degree : ℂ)+1) *
        SingularIndex.Q (fun j => r.reading F α i (code (w.get (E j))))
          (code.symm (e.symm none))) := by
  intro d w code
  let u := List.ofFn (fun j : Fin d => code.symm (e (code j)))
  have len : u.length = d := List.length_ofFn
  have cap : u.length ≤ d^(l+1) := by
    rw [len,pow_succ]
    exact Nat.le_mul_of_pos_left _ (pow_pos (Nat.succ_pos r.degree) _)
  obtain ⟨Z,mono,entry⟩ := SingularIndex.recut a (l+1) u cap
  let E := (finCongr len.symm).toEmbedding.trans Z
  have labels (j : Fin d) : (E j).val / d = j.val ∧ code (w.get (E j)) = e (code j) := by
    have x := entry (finCongr len.symm j)
    refine ⟨x.1,?_⟩
    have elem : u.get (finCongr len.symm j) = code.symm (e (code j)) := by
      change (List.ofFn (fun i : Fin d => code.symm (e (code i))))[j.val]'(by rw [List.length_ofFn]; exact j.isLt) = _
      rw [List.getElem_ofFn]
    exact (congrArg code (x.2.1.trans elem)).trans (code.apply_symm_apply _)
  refine ⟨E,fun x y h => mono (show finCongr len.symm x < finCongr len.symm y from h),labels,?_⟩
  intro i
  have agree : (fun j => r.reading F α i (code (w.get (E j)))) = (r.reading F α i ∘ e) ∘ code :=
    funext fun j => congrArg (r.reading F α i) (labels j).2
  rw [agree]
  have eq : SingularIndex.Q ((r.reading F α i ∘ e) ∘ code) =
      SingularIndex.Q (r.reading F α i ∘ e) ∘ code := SingularIndex.commute _ _
  rw [eq,Function.comp_apply,code.apply_symm_apply]
  exact r.contrast_exact F α i e

/-- Encode the complete sheet list in a depth-two expansion. Its first
block holds the reference. This definition reads only the encoded list. -/
def tileRow : Fin N → ℂ :=
  let a : Fin (r.degree + 1) := 0
  let t := SingularIndex.thue (r.degree+1)
  let code := finSuccEquiv r.degree
  let E := (r.indexed_row F α a (Equiv.refl _) 0).choose
  fun i => -((r.degree : ℂ)+1) *
    SingularIndex.Q (fun j => r.reading F α i (code ((t.iter 2 a).get (E j))))
      (code.symm none)

theorem tileRow_eq : r.tileRow F α = heckeRowVec F S α r :=
  funext fun i => ((r.indexed_row F α 0 (Equiv.refl _) 0).choose_spec.2.2 i).symm

end HeckeConstraint


abbrev Projected := (Fin N → ℂ) ⧸ cuspKernel F

def relations (k : ℕ) : Submodule ℂ (Projected F) :=
  let P := (cuspKernel F).mkQ
  Submodule.span ℂ ((fun r : HeckeConstraint n S => P (r.tileRow F α)) ''
    ↑(splitHeckeAscent F S α P ∅ k))

theorem relations_mono : Monotone (relations F S α) :=
  monotone_nat_of_le_succ fun k => Submodule.span_mono
    (Set.image_mono (splitHeckeAscent_mono F S α (cuspKernel F).mkQ ∅ k))

theorem actual_relations (k : ℕ) :
    relations F S α k = Submodule.span ℂ
      ((fun r => (cuspKernel F).mkQ (heckeRowVec F S α r)) ''
        ↑(splitHeckeAscent F S α (cuspKernel F).mkQ ∅ k)) := by
  simp only [relations,HeckeConstraint.tileRow_eq]

theorem relations_fixed (k : ℕ) (hk : N ≤ k) :
    relations F S α k = relations F S α N := by
  rw [actual_relations,actual_relations]
  exact (splitHeckeAscent_stabilizes F S α (cuspKernel F).mkQ ∅ k hk).trans
    (splitHeckeAscent_stabilizes F S α (cuspKernel F).mkQ ∅ N le_rfl).symm

variable {A : Type} (marks : A → Fin N → ℂ)

def differences (k : ℕ) : Set (A × A) :=
  {p | (cuspKernel F).mkQ (marks p.1 - marks p.2) ∉ relations F S α k}

def forgetSwap (k : ℕ) (p : differences F S α marks (k+1)) :
    differences F S α marks k :=
  ⟨p.val,fun h => p.property (relations_mono F S α (Nat.le_succ k) h)⟩

def reverseSwap (k : ℕ) (p : differences F S α marks k) :
    differences F S α marks k := by
  refine ⟨p.val.swap,fun e => p.property ?_⟩
  have h := (relations F S α k).neg_mem e
  rw [← map_neg,neg_sub] at h
  exact h

theorem reverse_twice (k : ℕ) (p : differences F S α marks k) :
    reverseSwap F S α marks k (reverseSwap F S α marks k p) = p := rfl

theorem reverse_free (k : ℕ) (p : differences F S α marks k) :
    reverseSwap F S α marks k p ≠ p := by
  intro e
  have eq : p.val.2 = p.val.1 := congrArg (fun z => z.val.1) e
  apply p.property
  rw [eq,sub_self,map_zero]
  exact Submodule.zero_mem _

theorem signed_survivors [Fintype A] (k : ℕ) :
    ∑ p : differences F S α marks k, (marks p.val.1 - marks p.val.2) = 0 := by
  rw [SwapSheetRank.sum_by_orbits (ι := reverseSwap F S α marks k)
    (hι := reverse_twice F S α marks k) (reverse_free F S α marks k)]
  exact Finset.sum_eq_zero fun _ _ => (sub_add_sub_cancel _ _ _).trans (sub_self _)

theorem swap_survival [Fintype A] :
    let f := forgetSwap F S α marks
    CompleteSurvival.{0,0} (L := fun k => ↥(differences F S α marks k)) f ∧
    ∀ k ≥ N, ∀ p : differences F S α marks k,
      ∃! b : Thread (L := fun k => ↥(differences F S α marks k)) f, b.val k = p := by
  intro f
  obtain ⟨cs,_⟩ := complete_survival.{0,0} (L := fun k => ↥(differences F S α marks k)) f
  refine ⟨cs,fun k hk p => ?_⟩
  have alive (l : ℕ) : p.val ∈ differences F S α marks l := by
    intro e
    apply p.property
    rcases le_total l k with h|h
    · exact relations_mono F S α h e
    rw [relations_fixed F S α k hk,← relations_fixed F S α l (hk.trans h)]
    exact e
  refine ⟨⟨fun l => ⟨p.val,alive l⟩,fun _ => rfl⟩,rfl,fun b eq => ?_⟩
  have original (l : ℕ) : (b.val l).val = (b.val 0).val := by
    induction l with
    | zero => rfl
    | succ l ih => exact (congrArg Subtype.val (b.property l)).trans ih
  exact Subtype.ext (funext fun l => Subtype.ext
    ((original l).trans ((original k).symm.trans (congrArg Subtype.val eq))))

def mark (g : GL (Fin n) 𝔸[ℚ]) (b : Bool) : Fin N → ℂ := if b then adelicEv F g else 0

theorem mark_survival (g : GL (Fin n) 𝔸[ℚ]) (k : ℕ) :
    (true,false) ∈ differences F S α (mark F g) k ↔
    Nonempty (SplitHeckeSurvivalLevel F S α g (cuspKernel F).mkQ
      (splitHeckeAscent F S α (cuspKernel F).mkQ ∅) k) := by
  simp only [differences,Set.mem_ofPred_eq,mark,if_true,Bool.false_eq_true,if_false,
    sub_zero,actual_relations,SplitHeckeSurvivalLevel,nonempty_subtype,exists_const]


open Foundations.Substitutions.Dynamics.BalancedEnumeration
open Foundations.Substitutions.Dynamics.CoincidenceObstruction
open Foundations.Substitutions.Evolution.FiniteSurvivalSlots
open PisotSpec.IntrinsicTiling

namespace HeckeConstraint
variable {S} (r : HeckeConstraint n S)

/-- Apply the arbitrary-alphabet exchange to the very row of cosets
used by this Hecke operator. All occurrences retain their slot labels. -/
theorem sheet_swap (a b : Fin r.degree) :
    let σ := ATG.fan r.degree
    (a = b ∨ ReachesCoincidence σ.img ([a,b],[b,a])) ∧
    ((jointMatrix σ [a,b] [b,a]).map (Int.castRingHom ℚ)).rank = 2*r.degree ∧
    (∀ j : Fin ([a,b].flatMap σ.img).length,
      ∃! p : PisotSpec.IntrinsicTiling.Slot σ [a,b] × PisotSpec.IntrinsicTiling.Slot σ [b,a], place σ [a,b] p.1 = j ∧
        place σ [b,a] p.2 = finCongr (same_width σ (SingularIndex.swap_balance a b)) j) := by
  intro σ
  have eq := SingularIndex.swap_balance a b
  refine ⟨?_,?_,column_unique σ eq⟩
  · by_cases same : a = b
    · exact Or.inl same
    apply Or.inr
    apply swap_reaches_of_letters_coincide σ.img same
    have live : (List.ofFn (id : Fin r.degree → Fin r.degree)) ≠ [] :=
      fun h => r.degree_pos.ne' (by simpa using congrArg List.length h)
    obtain ⟨x,w,head⟩ := List.exists_cons_of_ne_nil live
    exact ⟨1,x,[],[],w,w,by simp [Foundations.WordSubstitution.substituteIterate,
      Foundations.WordSubstitution.substituteWord,σ,ATG.fan,head],by
      simp [Foundations.WordSubstitution.substituteIterate,Foundations.WordSubstitution.substituteWord,
        σ,ATG.fan,head],Or.inl rfl⟩
  · rw [full_rank σ eq]
    simp [σ,ATG.fan,two_mul]

theorem sheet_swap_thread (a b : ℕ → Fin r.degree) :
    let seq := [(ATG.fan r.degree).img]
    let down := restrictTable (fun k => SingularIndex.swap_balance (a k) (b k)) seq
    CompleteSurvival.{0,0} down ∧ ∃! _t : Thread down, True :=
  let h := SingularIndex.arbitrary_swap a b [(ATG.fan r.degree).img]
  ⟨h.1,h.2.1⟩

end HeckeConstraint

/-- The actual signed vector after eliminating all parabolic and Hecke
rows. The all-prime quotient already occurs at the finite rank cutoff. -/
def finalMap : (Fin N → ℂ) →ₗ[ℂ] ((Projected F) ⧸ relations F S α N) :=
  (relations F S α N).mkQ.comp (cuspKernel F).mkQ

theorem parabolic_zero (c : CuspConstraint n) :
    finalMap F S α (cuspRowVec F c) = 0 := by
  have hit : cuspRowVec F c ∈ cuspKernel F :=
    Submodule.subset_span (Set.mem_range_self c)
  have zero : (cuspKernel F).mkQ (cuspRowVec F c) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hit
  rw [finalMap,LinearMap.comp_apply,zero,map_zero]

theorem equation (r : HeckeConstraint n S) :
    finalMap F S α (heckeRowVec F S α r) = 0 := by
  have hit : (cuspKernel F).mkQ (heckeRowVec F S α r) ∈ relations F S α N := by
    rw [actual_relations,splitHeckeAscent_stabilizes F S α _ _ N le_rfl]
    exact Submodule.subset_span ⟨r,rfl⟩
  exact (Submodule.Quotient.mk_eq_zero _).mpr hit

theorem all_prime_action (r : HeckeConstraint n S) :
    ∑ j : Fin r.degree, finalMap F S α (adelicEv F (r.atSheet j)) =
    r.expected α • finalMap F S α (adelicEv F r.g) := by
  have rows : heckeRowVec F S α r =
      (∑ j : Fin r.degree, adelicEv F (r.atSheet j)) - r.expected α • adelicEv F r.g := by
    funext i
    rw [HeckeConstraint.index_exact]
    simp only [HeckeConstraint.reading,Finset.sum_sub_distrib,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Pi.sub_apply,Finset.sum_apply,
      Pi.smul_apply,smul_eq_mul]
    rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr r.degree_pos.ne')]
  have h := equation F S α r
  rw [rows,map_sub,map_sum,map_smul,sub_eq_zero] at h
  exact h

/-- Each terminal ordered pair produces a nonzero signed value on
that same quotient, unchanged by normalization of the common component. -/
theorem surviving_difference (p : differences F S α marks N) :
    finalMap F S α (marks p.val.1) ≠ finalMap F S α (marks p.val.2) := by
  intro eq
  have z := sub_eq_zero.mpr eq
  rw [← map_sub] at z
  exact p.property ((Submodule.Quotient.mk_eq_zero _).mp z)

/-- Arbitrarily swap the reference letter into any address. On the
terminal quotient the centered reading there is exactly zero, at every
place and in every rank. No division by a possibly vanishing eigenvalue. -/
theorem surviving_contrast (r : HeckeConstraint n S) (a : Option (Fin r.degree)) :
    finalMap F S α (fun i => SingularIndex.Q (r.reading F α i ∘ Equiv.swap none a) a) = 0 := by
  let v := fun i => SingularIndex.Q (r.reading F α i ∘ Equiv.swap none a) a
  have eq : heckeRowVec F S α r = -((r.degree : ℂ)+1) • v := by
    funext i
    have h := r.contrast_exact F α i (Equiv.swap none a)
    simpa only [Equiv.symm_swap,Equiv.swap_apply_left,Pi.smul_apply,smul_eq_mul] using h
  have zero := equation F S α r
  rw [eq,map_smul] at zero
  have nz : -((r.degree : ℂ)+1) ≠ 0 := by
    rw [neg_ne_zero,← Nat.cast_succ]
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  exact (smul_eq_zero.mp zero).resolve_left nz

/-- On the original mark, the universal action and the complete
parabolic family are realized simultaneously in the same quotient. -/
theorem joint_action (g : GL (Fin n) 𝔸[ℚ]) :
    let y := fun b => finalMap F S α (adelicEv F b)
    (∀ c, finalMap F S α (cuspRowVec F c) = 0) ∧
    (∀ r : HeckeConstraint n S, ∑ j : Fin r.degree, y (r.atSheet j) = r.expected α • y r.g) ∧
    (∀ r : HeckeConstraint n S, ∀ a : Option (Fin r.degree),
      finalMap F S α (fun i => SingularIndex.Q (r.reading F α i ∘ Equiv.swap none a) a) = 0) ∧
    (y g ≠ 0 ↔ Nonempty (SplitHeckeSurvivalLevel F S α g (cuspKernel F).mkQ
      (splitHeckeAscent F S α (cuspKernel F).mkQ ∅) N)) := by
  intro y
  refine ⟨parabolic_zero F S α,all_prime_action F S α,surviving_contrast F S α,?_⟩
  rw [← mark_survival]
  simp only [differences,Set.mem_ofPred_eq,mark,if_true,Bool.false_eq_true,if_false,sub_zero]
  exact not_congr (Submodule.Quotient.mk_eq_zero _)

/-- One scalar functional for the entire finite population, including
all swaps at once. No separation assumption on the marks. -/
theorem simultaneous_readout [Fintype A] :
    ∃ L : (Fin N → ℂ) →ₗ[ℂ] ℂ,
      (∀ c : EigenConstraint n S, L (adelicRowVec F S α c) = 0) ∧
      ∀ a b, L (marks a) ≠ L (marks b) ↔ (a,b) ∈ differences F S α marks N := by
  let v (p : differences F S α marks N) :=
    finalMap F S α (marks p.val.1) - finalMap F S α (marks p.val.2)
  have nz (p) : v p ≠ 0 := sub_ne_zero.mpr (surviving_difference F S α marks p)
  obtain ⟨l,sep⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℂ) v nz
  refine ⟨l.comp (finalMap F S α),fun c => ?_,fun a b => ⟨fun ne => ?_,fun p => ?_⟩⟩
  · have zero : finalMap F S α (adelicRowVec F S α c) = 0 := by
      cases c with
      | hecke p hp π hπ j lo hj g => exact equation F S α ⟨p,hp,π,hπ,j,lo,hj,g⟩
      | cusp k lo hi g meas borel μ haar => exact parabolic_zero F S α ⟨k,lo,hi,g,meas,borel,μ,haar⟩
    rw [LinearMap.comp_apply,zero,map_zero]
  · intro hit
    have e : finalMap F S α (marks a - marks b) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr hit
    rw [map_sub,sub_eq_zero] at e
    exact ne (congrArg l e)
  · have h := sep ⟨(a,b),p⟩
    dsimp only [v] at h
    rw [map_sub] at h
    exact sub_ne_zero.mp h

open private adelicEigenformOfLinearFunctional from Foundations.NumberTheory.AbelianSurfaces.PointCounts.GLOrbitTransport

/-- Use the actual GL orbit input interface. A surviving pair provides a
normalization point. One eigenform distinguishes every surviving pair in
the given finite family, and identifies precisely the collapsed ones. -/
theorem read_surviving_family [Fintype A]
    (hZ : ∀ i (γ : GL (Fin n) ℚ) (hγ : ratFinite n γ ∈ integralLevelGL n)
      (a : GL (Fin n) ℝ) (k : integralLevelGL n),
      F i (ratArch n γ * a) (⟨ratFinite n γ, hγ⟩ * k) = F i a k)
    (hcont : ∀ i, Continuous (fun p : GL (Fin n) ℝ × integralLevelGL n => F i p.1 p.2))
    (hbd : ∀ i, ∃ C, ∀ (a : GL (Fin n) ℝ) (k : integralLevelGL n), ‖F i a k‖ ≤ C)
    (hunr : ∀ i, ∀ p ∉ S, ∀ (u : glK p n) (a : GL (Fin n) ℝ) (k : integralLevelGL n),
      F i a (k * embedIntegralGL n p u) = F i a k)
    (g : A → GL (Fin n) 𝔸[ℚ]) (p : differences F S α (adelicEv F ∘ g) N) :
    ∃ e : FormsOfAllRanks.Statement.Eigenform n ℚ, e.S = S ∧ e.α = α ∧
      (e.φ (g p.val.1) = 1 ∨ e.φ (g p.val.2) = 1) ∧
      ∀ a b, e.φ (g a) ≠ e.φ (g b) ↔ (a,b) ∈ differences F S α (adelicEv F ∘ g) N := by
  obtain ⟨L,rows,matchAt⟩ := simultaneous_readout F S α (adelicEv F ∘ g)
  have diff := (matchAt p.val.1 p.val.2).mpr p.property
  have live : ∃ a, (a = p.val.1 ∨ a = p.val.2) ∧ L (adelicEv F (g a)) ≠ 0 := by
    by_cases h : L (adelicEv F (g p.val.1)) = 0
    · exact ⟨_,Or.inr rfl,fun z => diff (h.trans z.symm)⟩
    exact ⟨_,Or.inl rfl,h⟩
  obtain ⟨a,endpoint,nz⟩ := live
  let c := (L (adelicEv F (g a)))⁻¹
  have normal : (c • L) (adelicEv F (g a)) = 1 := inv_mul_cancel₀ nz
  have kill (r) : (c • L) (adelicRowVec F S α r) = 0 := by
    rw [LinearMap.smul_apply,rows,smul_zero]
  obtain ⟨e,hS,hα,_,eval⟩ :=
    adelicEigenformOfLinearFunctional F hZ hcont hbd S hunr α (g a) (c • L) normal kill
  refine ⟨e,hS,hα,?_,fun b d => ?_⟩
  · have ha := (eval (g a)).trans normal
    rcases endpoint with eq|eq
    · exact Or.inl (eq ▸ ha)
    · exact Or.inr (eq ▸ ha)
  rw [eval,eval,LinearMap.smul_apply,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul,
    Ne,mul_right_inj' (show c ≠ 0 from inv_ne_zero nz)]
  exact matchAt b d

#print axioms simultaneous_readout
#print axioms read_surviving_family

#print axioms HeckeConstraint.indexed_row
#print axioms joint_action
#print axioms surviving_contrast
#print axioms HeckeConstraint.sheet_swap
#print axioms HeckeConstraint.sheet_swap_thread
#print axioms HeckeConstraint.swap_read
#print axioms signed_survivors
#print axioms swap_survival
#print axioms mark_survival
#print axioms all_prime_action
#print axioms parabolic_zero
#print axioms surviving_difference
end
end Foundations.NumberTheory.AbelianSurfaces.PointCounts.GLOrbitTransport

namespace SingularHeckeAudit
open Lean Foundations.NumberTheory.AbelianSurfaces.PointCounts

private partial def visit (env : Environment) (root : Name) : StateM NameSet Unit := do
  if (← get).contains root then return
  modify (·.insert root)
  if let some c := env.find? root then
    for n in c.getUsedConstantsAsSet do
      if n.toString.contains "Foundations." || n.toString.contains "SwapSheetRank." ||
         n.toString.contains "PisotSpec." then visit env n

set_option maxHeartbeats 6000000 in
run_cmd do
  let env ← getEnv
  let verify := fun (root : Name) (required : List Name) => do
    let names := ((visit env root).run {}).2.toList
    let hits := names.filter fun n =>
      ["Galois","Faltings","UpperHalfPlane","Asymptotics","RankTwoEigenform",
       "ClassicalSiegelForm","ModularForm","Surface.action","Surface.placesFrob"].any
        fun token => n.toString.contains token
    unless hits.isEmpty do throwError "Unexpected dependencies for {root}: {hits}"
    for target in required do
      unless names.contains target do throwError "Missing dependency of {root}: {target}"
    logInfo m!"{root} passed the swap audit ({names.length} project declarations)."
  verify ``GLOrbitTransport.HeckeConstraint.sheet_swap
    [``Foundations.Substitutions.Dynamics.CoincidenceObstruction.swap_reaches_of_letters_coincide,
      ``Foundations.Substitutions.Evolution.FiniteSurvivalSlots.full_rank]
  verify ``GLOrbitTransport.HeckeConstraint.sheet_swap_thread
    [``Foundations.Substitutions.Evolution.FiniteSurvivalSlots.table_survival,
      ``Foundations.Logic.Survival.complete_survival]
  verify ``GLOrbitTransport.swap_survival
    [``Foundations.Logic.Survival.complete_survival,``GLOrbitTransport.splitHeckeAscent_stabilizes]
  verify ``GLOrbitTransport.signed_survivors [``SwapSheetRank.sum_by_orbits]
  verify ``GLOrbitTransport.read_surviving_family
    [``GLOrbitTransport.HeckeConstraint.tileRow,``GLOrbitTransport.HeckeConstraint.indexed_row,
     ``SingularIndex.recut,``SingularIndex.Q,``HeckeCoincidence.strict_sum,
     ``GLOrbitTransport.parabolic_zero,``GLOrbitTransport.equation,
     ``GLOrbitTransport.simultaneous_readout]
end SingularHeckeAudit
