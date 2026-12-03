import Foundations.Substitutions.Dynamics.AffineHistoryMoments
import Foundations.Substitutions.Dynamics.FiniteMomentObservation
import Foundations.Substitutions.Dynamics.OriginalHistoryMemory

/-! Full finite indexed flow and synchronized two-history detector.
All edges remain indexed, including equal-target edges and coincidence
exits. The finite witness bound concerns ORIGINAL count memory only; it
does not assert that persistent NC must create such memory. -/
namespace Foundations.Substitutions.Dynamics.FiniteAffineMomentFlow

open AffineHistoryMoments FiniteMomentObservation

variable {R V E A : Type*} [CommRing R] [Nontrivial R]
  [Fintype V] [DecidableEq V] [Fintype E] [Fintype A] [DecidableEq A]

abbrev Coordinate (V A : Type*) := V × (Option A × Option A)

def unpack (x : Coordinate V A → R) (v : V) : Matrix (Option A) (Option A) R :=
  fun i j => x (v,(i,j))

def positionedAtom (v : V) (weight : R) (value : A → R) : Coordinate V A → R :=
  fun coordinate => if coordinate.1=v then atom weight value coordinate.2.1 coordinate.2.2 else 0

def step (M : Matrix A A R) (source target : E → V) (probability : E → R)
    (digit : E → A → R) : (Coordinate V A → R) →ₗ[R] (Coordinate V A → R) where
  toFun x := fun v => ∑ e, if target e=v.1 then
    probability e * advance M (digit e) (unpack x (source e)) v.2.1 v.2.2 else 0
  map_add' x y := by
    ext v
    have hu (s : V) : unpack (x+y) s=unpack x s+unpack y s := rfl
    simp_rw [hu,advance_add]
    simp only [Matrix.add_apply,Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e he
    split_ifs <;> ring
  map_smul' c x := by
    ext v
    have hu (s : V) : unpack (c • x) s=c • unpack x s := rfl
    simp_rw [hu,advance_smul]
    simp [Matrix.smul_apply,smul_eq_mul,mul_left_comm,mul_assoc,Finset.mul_sum]

/-- Exact one-step path semantics: all original outgoing indexed edges
are included separately. Linearity then transports any finite history
distribution and every successive refinement without a history cap. -/
theorem step_positionedAtom (M : Matrix A A R) (source target : E → V)
    (probability : E → R) (digit : E → A → R) (v : V) (weight : R) (value : A → R) :
    step M source target probability digit (positionedAtom v weight value)=
      ∑ e, if source e=v then
        positionedAtom (target e) (probability e*weight) (M.mulVec value+digit e) else 0 := by
  ext coordinate
  simp only [step,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro e he
  by_cases hs : source e=v
  · have hu : unpack (positionedAtom v weight value) (source e)=atom weight value := by
      ext i j
      simp [unpack,positionedAtom,hs]
    rw [hu,advance_atom]
    by_cases ht : target e=coordinate.1
    · simp [hs,ht,positionedAtom,atom,Matrix.smul_apply,smul_eq_mul,mul_assoc]
    · simp [hs,ht,Ne.symm ht,positionedAtom]
  · have hu : unpack (positionedAtom v weight value) (source e)=0 := by
      ext i j
      simp [unpack,positionedAtom,hs]
    rw [hu]
    simp [hs,advance]

def pairSource (source : E → V) (e : E × E) : V × V := (source e.1,source e.2)
def pairTarget (target : E → V) (e : E × E) : V × V := (target e.1,target e.2)
def pairProbability (probability : E → R) (e : E × E) : R := probability e.1*probability e.2
def pairDigit (digit : E → A → R) (e : E × E) : A → R := digit e.1-digit e.2

def synchronizedStep (M : Matrix A A R) (source target : E → V)
    (probability : E → R) (digit : E → A → R) :
    (Coordinate (V × V) A → R) →ₗ[R] (Coordinate (V × V) A → R) :=
  step M (pairSource source) (pairTarget target) (pairProbability probability) (pairDigit digit)

def initialPair (root : V) : Coordinate (V × V) A → R :=
  fun v => if v.1=(root,root) then atom 1 (0 : A → R) v.2.1 v.2.2 else 0

def memoryReadout (noncoincident : V → Bool) : (Coordinate (V × V) A → R) →ₗ[R] R where
  toFun x := ∑ v, if noncoincident v then ∑ a, x ((v,v),(some a,some a)) else 0
  map_add' x y := by
    simp only [Pi.add_apply,Finset.sum_add_distrib]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v hv
    split_ifs <;> simp
  map_smul' c x := by simp [Pi.smul_apply,smul_eq_mul,Finset.mul_sum]

/-- Every pair of histories has the same length. It begins at ONE root
with zero difference, then retains the two actual digit choices separately. -/
theorem pair_step_difference (M : Matrix A A R) (digit : E → A → R)
    (e f : E) (x y : A → R) :
    M.mulVec (x-y)+pairDigit digit (e,f)=
      (M.mulVec x+digit e)-(M.mulVec y+digit f) := by
  rw [Matrix.mulVec_sub]
  unfold pairDigit
  abel

/-- An explicit all-depth bound for the synchronized ORIGINAL memory
detector: if any nonzero readout occurs, one occurs before N^2*(n+1)^2.
No history depth cap, determinant restriction or residue cutoff is used. -/
theorem finite_memory_witness (M : Matrix A A R) (source target : E → V)
    (probability : E → R) (digit : E → A → R) (root : V)
    (noncoincident : V → Bool)
    (nonzero : ∃ k,
      memoryReadout noncoincident
        (((synchronizedStep M source target probability digit :
          (Coordinate (V × V) A → R) → Coordinate (V × V) A → R)^[k]) (initialPair root))≠0) :
    ∃ k < (Fintype.card V)^2*(Fintype.card A+1)^2,
      memoryReadout noncoincident
        (((synchronizedStep M source target probability digit :
          (Coordinate (V × V) A → R) → Coordinate (V × V) A → R)^[k]) (initialPair root))≠0 := by
  obtain ⟨k,hk,he⟩ := linear_finite_nonzero_witness
    (synchronizedStep M source target probability digit) (memoryReadout noncoincident)
    (initialPair root) nonzero
  refine ⟨k,?_,he⟩
  have card : Fintype.card (Coordinate (V × V) A)=
      (Fintype.card V)^2*(Fintype.card A+1)^2 := by
    simp only [Coordinate,Fintype.card_prod,Fintype.card_option,pow_two] <;> ring
  rwa [card] at hk

end Foundations.Substitutions.Dynamics.FiniteAffineMomentFlow
