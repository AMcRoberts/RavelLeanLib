import Foundations.Substitutions.Geometry.GammaCarrierClosure
import Foundations.Substitutions.Geometry.GammaLastChildDescent

/-! Finite integer cuts of Gamma expansions do not require Property (F). -/
namespace Foundations.Substitutions.Geometry.ExactGamma

open Foundations.WordSubstitution Foundations.Spectral
open Foundations.Substitutions.Dynamics Foundations.Substitutions.Dynamics.ExactQCarrier
open Foundations.FiniteAdelicCarrier.Executable

variable {B : Type*} [Fintype B] [DecidableEq B]

theorem rationalize_zadd (rank : ℕ) (x y : ZVector) :
    rationalizeZVector rank (zadd rank x y) = rationalizeZVector rank x+rationalizeZVector rank y := by
  funext i
  simp only [rationalizeZVector_apply,Pi.add_apply,zcoeff_zadd_of_lt _ _ _ _ i.isLt]
  push_cast
  rfl

theorem rationalize_zzero (rank : ℕ) : rationalizeZVector rank (zzero rank) = 0 := by
  funext i
  simp only [rationalizeZVector_apply,Pi.zero_apply,zcoeff_zzero_of_lt _ _ i.isLt,Int.cast_zero]

theorem zero_mem_exactQ_of_head_selfloop (σ : Substitution B) (a : B)
    (tail : List B) (hhead : σ a = a::tail) : (0 : StrandLattice B) ∈ exactQ σ a := by
  let e : PrefixSuffixStep B := ⟨a,a,[],tail⟩
  have he : e.Valid σ := hhead
  have hv (n : ℕ) : PrefixSuffixPathValid σ (List.replicate n e) := by
    induction n with
    | zero => trivial
    | succ n ih =>
      cases n with
      | zero => exact ⟨he,trivial⟩
      | succ n => exact ⟨he,rfl,ih⟩
  have hend (n : ℕ) : PrefixSuffixPathEndsAt a (List.replicate n e) := by
    cases n with
    | zero => trivial
    | succ n => simp [PrefixSuffixPathEndsAt,e,List.getLast?_replicate]
  refine ⟨[],⟨trivial,trivial,?_⟩,?_⟩
  · intro n
    refine ⟨List.replicate n e,by simp,?_,?_,?_⟩
    · intro f hf
      have hfe : f = e := (List.mem_replicate.mp hf).2
      subst f
      rfl
    · simpa using hv n
    · simpa using hend n
  · simp [mtPathLatticeAddress]

/-- The head map `c ↦ first letter of σ(c)`. -/
def headMap (σ : Substitution B) (hne : NonErasing σ) (c : B) : B :=
  (σ c).head (hne.image_ne_nil c)

/-- The head map has a periodic letter (finite alphabet). -/
theorem exists_head_cycle (σ : Substitution B) (hne : NonErasing σ) [Nonempty B] :
    ∃ a : B, ∃ k : ℕ, 0 < k ∧ (headMap σ hne)^[k] a = a := by
  obtain ⟨i, j, hij, he⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun n : ℕ => (headMap σ hne)^[n] (Classical.arbitrary B))
  rcases lt_or_gt_of_ne hij with h | h
  · refine ⟨(headMap σ hne)^[i] (Classical.arbitrary B), j - i, by omega, ?_⟩
    rw [← Function.iterate_add_apply, show j - i + i = j by omega]
    exact he.symm
  · refine ⟨(headMap σ hne)^[j] (Classical.arbitrary B), i - j, by omega, ?_⟩
    rw [← Function.iterate_add_apply, show i - j + j = i by omega]
    exact he

/-- **Zero lies in `Q(a)` for every letter on a cycle of the head map**: going backward
around the cycle gives zero-prefix paths of every length ending at `a`. -/
theorem zero_mem_exactQ_of_head_cycle (σ : Substitution B) (hne : NonErasing σ) (a : B)
    (k : ℕ) (hk : 0 < k) (hcyc : (headMap σ hne)^[k] a = a) :
    (0 : StrandLattice B) ∈ exactQ σ a := by
  set H := headMap σ hne with hH
  -- backward chain along the cycle
  let c : ℕ → B := fun i => H^[(k - 1) * i] a
  have hcyc' : ∀ m, H^[k] (H^[m] a) = H^[m] a := by
    intro m
    rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hcyc]
  have hstep : ∀ i, H (c (i + 1)) = c i := by
    intro i
    show H (H^[(k - 1) * (i + 1)] a) = H^[(k - 1) * i] a
    have h1 : H (H^[(k - 1) * (i + 1)] a) = H^[(k - 1) * (i + 1) + 1] a :=
      (Function.iterate_succ_apply' H _ a).symm
    rw [h1, show (k - 1) * (i + 1) + 1 = k + (k - 1) * i by rw [Nat.mul_succ]; omega,
      Function.iterate_add_apply, hcyc']
  let edge : ℕ → PrefixSuffixStep B := fun i =>
    ⟨c (i + 1), c i, [], (σ (c (i + 1))).tail⟩
  have hedge : ∀ i, (edge i).Valid σ := by
    intro i
    show σ (c (i + 1)) = [] ++ [c i] ++ (σ (c (i + 1))).tail
    rw [← hstep i]
    simp only [List.nil_append, List.singleton_append, hH, headMap]
    exact (List.cons_head_tail (hne.image_ne_nil _)).symm
  let path : ℕ → List (PrefixSuffixStep B) := fun n => ((List.range n).reverse).map edge
  have hcons : ∀ n, path (n + 1) = edge n :: path n := by
    intro n; simp [path, List.range_succ]
  have hvalid : ∀ n, PrefixSuffixPathValid σ (path n) := by
    intro n
    induction n with
    | zero => trivial
    | succ n ih =>
      rw [hcons]
      cases n with
      | zero => exact ⟨hedge 0, trivial⟩
      | succ m => rw [hcons] at ih ⊢; exact ⟨hedge (m + 1), rfl, ih⟩
  have hends : ∀ n, PrefixSuffixPathEndsAt a (path n) := by
    intro n
    induction n with
    | zero => trivial
    | succ n ih =>
      cases n with
      | zero => simp [PrefixSuffixPathEndsAt, path, edge, c]
      | succ m =>
        rw [hcons m] at ih
        rw [hcons (m + 1), hcons m]
        simp only [PrefixSuffixPathEndsAt] at ih ⊢
        rw [List.getLast?_cons_cons]
        exact ih
  have hzero : ∀ n, ∀ e ∈ path n, e.pre = [] := by
    intro n
    induction n with
    | zero => intro e he; exact absurd he List.not_mem_nil
    | succ n ih =>
      intro e he
      rw [hcons] at he
      rcases List.mem_cons.1 he with rfl | he'
      · rfl
      · exact ih e he'
  have hlen : ∀ n, (path n).length = n := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => rw [hcons]; simp [ih]
  refine ⟨[], ⟨trivial, trivial, ?_⟩, ?_⟩
  · intro n
    exact ⟨path n, hlen n, hzero n, by simpa using hvalid n, by simpa using hends n⟩
  · simp [mtPathLatticeAddress]

theorem exactGamma_integer_cut (R : ExactPowerBasisRing) (σ : Substitution B)
    (AT : AlphabetTable B) (weight : B → ZVector) (P : PerronData σ)
    (E : QNativeExpandingRealization R P AT weight)
    (hne : NonErasing σ) (hw : ExactWeightTransportValid R σ weight)
    (hpre : GammaLastChild.PrefixReturns σ AT)
    (a : B) (hzero : (0 : StrandLattice B) ∈ exactQ σ a)
    (q : QCoordinateState R.rank)
    (hq : (q,a) ∈ exactGammaStates R σ AT weight P E) (n : ℕ) :
    ∃ (b : B) (r : QCoordinateState R.rank) (v : StrandLattice B),
      (r,b) ∈ exactGammaStates R σ AT weight P E ∧ v ∈ exactQ σ b ∧
      rationalBetaPowMul R n q = rationalizeZVector R.rank
        (latticePowerBasisVector R.rank AT weight v)+r := by
  induction n with
  | zero =>
    refine ⟨a,q,0,hq,hzero,?_⟩
    rw [rationalBetaPowMul_zero,latticePowerBasisVector_zero,rationalize_zzero,zero_add]
  | succ n ih =>
    obtain ⟨b,r,v,hr,hv,hdecomp⟩ := ih
    have hlen : 0 < (σ b).length := List.length_pos_of_ne_nil (hne.image_ne_nil b)
    obtain ⟨j,hj,hlo,hhi⟩ := exists_child_of_box R P AT weight E b hlen r hr.2.1 hr.2.2
    let e : PrefixSuffixStep B := ⟨b,(σ b).get ⟨j,hj⟩,(σ b).take j,(σ b).drop (j+1)⟩
    have he : e.Valid σ := by
      have h := (List.take_append_drop (j+1) (σ b)).symm
      rw [List.take_succ_eq_append_getElem hj] at h
      simpa only [PrefixSuffixStep.Valid,e,List.get_eq_getElem,List.append_assoc] using h
    let r' := rationalBetaMul R r - rationalizeZVector R.rank
      (wordPowerBasisVector R.rank weight ((σ b).take j))
    have hr' : (r',e.letter) ∈ exactGammaStates R σ AT weight P E :=
      ⟨GammaLastChild.child_mem_carrier σ R AT weight hw hne hpre hr.1 b j,hlo,hhi⟩
    refine ⟨e.letter,r',mtExactStep σ e v,hr',exactQ_step he rfl rfl hv,?_⟩
    rw [rationalBetaPowMul_succ,hdecomp,rationalBetaMul_add,
      rationalBetaMul_rationalizeZVector]
    unfold mtExactStep
    rw [latticePowerBasisVector_add,latticePowerBasisVector_incidence_of_weightTransport R AT σ weight hw,
      rationalize_zadd]
    have hpre : latticePowerBasisVector R.rank AT weight e.digit =
        wordPowerBasisVector R.rank weight ((σ b).take j) := by
      exact latticePowerBasisVector_wordVector R.rank AT weight e.pre
    rw [hpre]
    simp only [r']
    abel

theorem rationalBetaPowMul_comp (R : ExactPowerBasisRing) (n k : ℕ)
    (q : QCoordinateState R.rank) :
    rationalBetaPowMul R (n+k) q = rationalBetaPowMul R n (rationalBetaPowMul R k q) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_add,rationalBetaPowMul_succ,ih,rationalBetaPowMul_succ]

theorem betaInvPow_mem_localized (R : ExactPowerBasisRing) (σ : Substitution B)
    (AT : AlphabetTable B) (weight : B → ZVector)
    (hn : 0 < R.rank) (hc : (zcoeff R.relation 0 : ℚ) ≠ 0)
    (q : QCoordinateState R.rank) (hq : q ∈ betaLocalizedReturnCarrier R σ AT weight) (k : ℕ) :
    betaInvPow R k q ∈ betaLocalizedReturnCarrier R σ AT weight := by
  obtain ⟨n,v,hv,hqv⟩ := hq
  refine ⟨n+k,v,hv,?_⟩
  rw [rationalBetaPowMul_comp,rationalBetaPowMul_betaInvPow R hc hn k q]
  exact hqv

theorem expanding_betaPow (R : ExactPowerBasisRing) (σ : Substitution B)
    (AT : AlphabetTable B) (weight : B → ZVector) (P : PerronData σ)
    (E : QNativeExpandingRealization R P AT weight) (n : ℕ) (q : QCoordinateState R.rank) :
    E.value (rationalBetaPowMul R n q) = P.lam^n*E.value q := by
  induction n with
  | zero => simp
  | succ n ih => rw [rationalBetaPowMul_succ,E.beta,ih,pow_succ]; ring

end Foundations.Substitutions.Geometry.ExactGamma
