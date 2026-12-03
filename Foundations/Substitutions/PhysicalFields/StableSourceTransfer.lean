import Mathlib
import Foundations.Substitutions.PhysicalFields.BoundedReturnCocycle
import Foundations.Substitutions.PhysicalFields.OriginalStableWordBounds
import Foundations.Substitutions.PhysicalFields.CanonicalIntegerCocycle

/-! Actual legal source words supply the boundedness input of the direct
continuous-transfer construction. The source action/cocycle and language
realization are explicit; no measurable-continuity or atomlessness
conclusion is assumed. -/
namespace StableSourceTransfer
open Foundations.WordSubstitution OriginalStableWordBounds BoundedReturnCocycle
variable {X A : Type*} [TopologicalSpace X] [AddAction ℤ X]

def sourceWord (label : X → A) : ℕ → X → List A
  | 0, _ => []
  | n+1, x => label x::sourceWord label n ((1:ℤ) +ᵥ x)

/-- The integer cocycle's positive coordinates are the ACTUAL ordered
letter sums, derived from its one-step law. -/
theorem cocycle_nat_word (label : X → A) (w : A → ℂ) (c : ℤ → X → ℂ)
    (hc : ∀ n m x, c (n+m) x=c n (m +ᵥ x)+c m x)
    (hone : ∀ x, c 1 x=w (label x)) :
    ∀ n : ℕ, ∀ x, c (n:ℤ) x=weightSum w (sourceWord label n x) := by
  have hz (x : X) : c 0 x=0 := by
    have h := hc 0 0 x
    simpa using (add_left_cancel (by simpa using h.symm : c 0 x+c 0 x=c 0 x+0))
  intro n
  induction n with
  | zero => intro x; simpa [sourceWord,weightSum] using hz x
  | succ n ih =>
    intro x
    rw [Nat.cast_add,Nat.cast_one,hc,ih,hone]
    simp [sourceWord,weightSum,add_comm]

theorem cocycle_zero (c : ℤ → X → ℂ)
    (hc : ∀ n m x, c (n+m) x=c n (m +ᵥ x)+c m x) (x : X) : c 0 x=0 := by
  have h := hc 0 0 x
  have he : c 0 x+c 0 x=c 0 x+0 := by simpa using h.symm
  exact add_left_cancel he

theorem cocycle_negative (c : ℤ → X → ℂ)
    (hc : ∀ n m x, c (n+m) x=c n (m +ᵥ x)+c m x) (m : ℤ) (x : X) :
    c m x= -c (-m) (m +ᵥ x) := by
  have hz : c (-m) (m +ᵥ x)+c m x=0 := by
    rw [←hc,neg_add_cancel,cocycle_zero c hc]
  exact eq_neg_of_add_eq_zero_right hz

/-- Actual source-language realization discharges uniform boundedness.
Both integer time directions are retained; arbitrary original finite
alphabets, stable complex roots, and nonunit substitutions are allowed. -/
theorem bounded_source_cocycle [Fintype A]
    (sigma : A → List A) (label : X → A) (w : A → ℂ) (alpha : ℂ)
    (heigen : ∀ a, weightSum w (sigma a)=alpha*w a) (hstable : ‖alpha‖ < 1)
    (hlegal : ∀ n x, ∃ N a p q,
      substituteIterate sigma N a=p++sourceWord label n x++q)
    (c : ℤ → X → ℂ) (hc : ∀ n m x, c (n+m) x=c n (m +ᵥ x)+c m x)
    (hone : ∀ x, c 1 x=w (label x)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n x, ‖c n x‖ ≤ B := by
  obtain ⟨B,hB,hprefix,hfactor⟩ := stable_legal_word_bound sigma w alpha heigen hstable
  have hnat (n : ℕ) (x : X) : ‖c (n:ℤ) x‖ ≤ 2*B := by
    rw [cocycle_nat_word label w c hc hone]
    obtain ⟨N,a,p,q,hw⟩ := hlegal n x
    exact hfactor N a p (sourceWord label n x) q hw
  refine ⟨2*B,by positivity,?_⟩
  intro n x
  cases n with
  | ofNat n => exact hnat n x
  | negSucc n =>
    rw [cocycle_negative c hc,norm_neg]
    simpa using hnat (n+1) (Int.negSucc n +ᵥ x)

/-- Continuity follows from continuous labels and the original integer
action, rather than a continuity premise on the source eigenfunction. -/
theorem continuous_source_cocycle [TopologicalSpace A] [DiscreteTopology A]
    [ContinuousConstVAdd ℤ X]
    (label : X → A) (hlabel : Continuous label) (w : A → ℂ)
    (c : ℤ → X → ℂ) (hc : ∀ n m x, c (n+m) x=c n (m +ᵥ x)+c m x)
    (hone : ∀ x, c 1 x=w (label x)) : ∀ n, Continuous (c n) := by
  have hw : Continuous (fun x => w (label x)) :=
    (continuous_of_discreteTopology : Continuous w).comp hlabel
  have hn : ∀ n : ℕ, Continuous (c (n:ℤ)) := by
    intro n
    induction n with
    | zero =>
      have he : c 0=(fun _ => 0) := funext (cocycle_zero c hc)
      change Continuous (c 0)
      rw [he]
      exact continuous_const
    | succ n ih =>
      have he : c ((n+1:ℕ):ℤ)=(fun x => c (n:ℤ) ((1:ℤ) +ᵥ x)+w (label x)) := by
        funext x
        rw [Nat.cast_add,Nat.cast_one,hc,hone]
      rw [he]
      exact (ih.comp (continuous_const_vadd (1:ℤ))).add hw
  intro n
  cases n with
  | ofNat n => exact hn n
  | negSucc n =>
    have he : c (Int.negSucc n)=(fun x => -c ((n+1:ℕ):ℤ) (Int.negSucc n +ᵥ x)) := by
      funext x
      simpa using cocycle_negative c hc (Int.negSucc n) x
    rw [he]
    exact ((hn (n+1)).comp (continuous_const_vadd (Int.negSucc n))).neg

/-- Source composition: stable ORIGINAL substitution weights on a minimal
legal source admit a CONSTRUCTED continuous transfer. This does not yet
assemble the whole torus/solenoid or identify measurable eigenfunctions. -/
theorem stable_source_transfer [Fintype A] [TopologicalSpace A] [DiscreteTopology A]
    [ContinuousConstVAdd ℤ X] [AddAction.IsMinimal ℤ X]
    (sigma : A → List A) (label : X → A) (hlabel : Continuous label)
    (w : A → ℂ) (alpha : ℂ)
    (heigen : ∀ a, weightSum w (sigma a)=alpha*w a) (hstable : ‖alpha‖ < 1)
    (hlegal : ∀ n x, ∃ N a p q,
      substituteIterate sigma N a=p++sourceWord label n x++q)
    (c : ℤ → X → ℂ) (hc : ∀ n m x, c (n+m) x=c n (m +ᵥ x)+c m x)
    (hone : ∀ x, c 1 x=w (label x)) :
    ∃ U : X → ℂ, Continuous U ∧
      (∀ m x, U (m +ᵥ x)+c m x=U x) ∧
      (∀ x, U ((1:ℤ) +ᵥ x)+w (label x)=U x) := by
  obtain ⟨B,hB,hbound⟩ := bounded_source_cocycle sigma label w alpha heigen hstable hlegal c hc hone
  obtain ⟨U,hU,htransfer⟩ := continuous_complex_transfer c hc
    (continuous_source_cocycle label hlabel w c hc hone) (fun x => ⟨B,fun n => hbound n x⟩)
  refine ⟨U,hU,htransfer,?_⟩
  intro x
  simpa only [hone] using htransfer 1 x

/-- Final source form: the cocycle, its continuity, and its uniform bound
are ALL constructed. Only the original legal minimal labelled source and
original stable eigenweight data remain as inputs. -/
theorem stable_letter_transfer [Fintype A] [TopologicalSpace A] [DiscreteTopology A]
    [ContinuousConstVAdd ℤ X] [AddAction.IsMinimal ℤ X]
    (sigma : A → List A) (label : X → A) (hlabel : Continuous label)
    (w : A → ℂ) (alpha : ℂ)
    (heigen : ∀ a, weightSum w (sigma a)=alpha*w a) (hstable : ‖alpha‖ < 1)
    (hlegal : ∀ n x, ∃ N a p q,
      substituteIterate sigma N a=p++sourceWord label n x++q) :
    ∃ U : X → ℂ, Continuous U ∧
      (∀ m x, U (m +ᵥ x)+CanonicalIntegerCocycle.cocycle (fun y => w (label y)) m x=U x) ∧
      (∀ x, U ((1:ℤ) +ᵥ x)+w (label x)=U x) := by
  exact stable_source_transfer sigma label hlabel w alpha heigen hstable hlegal
    (CanonicalIntegerCocycle.cocycle (fun y => w (label y)))
    (CanonicalIntegerCocycle.cocycle_add (fun y => w (label y)))
    (CanonicalIntegerCocycle.cocycle_one (fun y => w (label y)))

/-- Finite combinations of ORIGINAL stable eigendirections also have a
continuous transfer. This supplies the whole stable cochain once its
original eigenbasis coordinates have been established. -/
theorem stable_combination_transfer {J : Type*} [Fintype J]
    [Fintype A] [TopologicalSpace A] [DiscreteTopology A]
    [ContinuousConstVAdd ℤ X] [AddAction.IsMinimal ℤ X]
    (sigma : A → List A) (label : X → A) (hlabel : Continuous label)
    (w : J → A → ℂ) (alpha coeff : J → ℂ)
    (heigen : ∀ j a, weightSum (w j) (sigma a)=alpha j*w j a)
    (hstable : ∀ j, ‖alpha j‖ < 1)
    (hlegal : ∀ n x, ∃ N a p q,
      substituteIterate sigma N a=p++sourceWord label n x++q) :
    ∃ U : X → ℂ, Continuous U ∧
      ∀ x, U ((1:ℤ) +ᵥ x)+(∑ j, coeff j*w j (label x))=U x := by
  classical
  have h (j : J) : ∃ U : X → ℂ, Continuous U ∧
      ∀ x, U ((1:ℤ) +ᵥ x)+w j (label x)=U x := by
    obtain ⟨U,hU,hall,hone⟩ := stable_letter_transfer sigma label hlabel (w j) (alpha j)
      (heigen j) (hstable j) hlegal
    exact ⟨U,hU,hone⟩
  choose U hU he using h
  refine ⟨fun x => ∑ j, coeff j*U j x,?_,?_⟩
  · exact continuous_finsetSum _ (fun j _ => continuous_const.mul (hU j))
  · intro x
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [← mul_add,he j x]

#print axioms cocycle_nat_word
#print axioms cocycle_negative
#print axioms bounded_source_cocycle
#print axioms continuous_source_cocycle
#print axioms stable_source_transfer
#print axioms stable_letter_transfer
#print axioms stable_combination_transfer
end StableSourceTransfer
