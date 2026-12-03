import Foundations.Substitutions.Dynamics.FiniteReturnChain
import Foundations.Substitutions.ComponentActions.ReturnFactorAction

/-! Extend the native ordered transport to arbitrary edge-chain arrays with
the prescribed original count phases. This tests whether a gauge could
exist even when its origins are not themselves represented by words. -/

namespace PisotSpec.Subst.FiniteReturnChain

open Foundations.Substitutions.Dynamics.OriginalHistoryMemory
open Foundations.Substitutions.ComponentActions.ReturnFactorAction

variable {A G : Type*} [Group G]

abbrev FullArray (A G : Type*) [Group G] :=
  (FreeGroup A →* Register A G) → Register A G

abbrev PhaseArray (A G : Type*) [Group G] :=
  (FreeGroup A →* Register A G) → G

def positionArray (z : FullArray A G) : PhaseArray A G :=
  fun f => (z f).right

def chainArray (z : FullArray A G) : ChainArray A G :=
  fun f => (z f).left.toAdd

def assemble (r : PhaseArray A G) (c : ChainArray A G) : FullArray A G :=
  fun f => ⟨Multiplicative.ofAdd (c f), r f⟩

theorem assemble_position_chain (z : FullArray A G) :
    assemble (positionArray z) (chainArray z) = z := by
  funext f
  exact SemidirectProduct.ext (ofAdd_toAdd _) rfl

/-- The two-sided transport uses exactly the indicated substitution and
the two literal prefix elements. It acts on arbitrary arrays. -/
def arrayTransport (S : FreeGroup A →* FreeGroup A) (a b : FreeGroup A)
    (z : FullArray A G) : FullArray A G :=
  fun f => (f a)⁻¹ * z (f.comp S) * f b

theorem arrayTransport_allReadings (S : FreeGroup A →* FreeGroup A)
    (a b g : FreeGroup A) :
    arrayTransport (G := G) S a b (allReadings g) = allReadings (a⁻¹ * S g * b) := by
  funext f
  simp [arrayTransport, allReadings]

/-- The translation on the chain fibre after fixing the original phase. -/
def chainInput (S : FreeGroup A →* FreeGroup A) (a b : FreeGroup A)
    (r : PhaseArray A G) : ChainArray A G :=
  chainArray (arrayTransport S a b (assemble r 0))

theorem positionArray_transport (S : FreeGroup A →* FreeGroup A) (a b : FreeGroup A)
    (z z' : FullArray A G) (same : positionArray z = positionArray z') :
    positionArray (arrayTransport S a b z) = positionArray (arrayTransport S a b z') := by
  funext f
  have h := congrFun same (f.comp S)
  simp only [positionArray, arrayTransport, SemidirectProduct.mul_right, SemidirectProduct.inv_right]
  change (f a).right⁻¹ * (z (f.comp S)).right * (f b).right =
    (f a).right⁻¹ * (z' (f.comp S)).right * (f b).right
  rw [show (z (f.comp S)).right = (z' (f.comp S)).right from h]

theorem chainArray_transport_assemble (S : FreeGroup A →* FreeGroup A) (a b : FreeGroup A)
    (r : PhaseArray A G) (c : ChainArray A G) :
    chainArray (arrayTransport S a b (assemble r c)) = leftMotion S a c + chainInput S a b r := by
  funext f x
  simp only [chainArray, arrayTransport, assemble, chainInput, leftMotion,
    Pi.add_apply, SemidirectProduct.mul_left,
    SemidirectProduct.mul_right, SemidirectProduct.inv_left, SemidirectProduct.inv_right,
    toAdd_mul, Pi.zero_apply]
  change -(shift (f a).right⁻¹ (f a).left.toAdd) x +
    shift (f a).right⁻¹ (c (f.comp S)) x +
    shift ((f a).right⁻¹ * r (f.comp S)) (f b).left.toAdd x =
    shift (f a).right⁻¹ (c (f.comp S)) x +
      (-(shift (f a).right⁻¹ (f a).left.toAdd) x +
        shift (f a).right⁻¹ (0 : Chain A G) x +
        shift ((f a).right⁻¹ * r (f.comp S)) (f b).left.toAdd x)
  unfold shift
  simp only [Pi.zero_apply, add_zero]
  abel

private theorem arrayTransport_comp (S T : FreeGroup A →* FreeGroup A)
    (a b c d : FreeGroup A) (z : FullArray A G) :
    arrayTransport T c d (arrayTransport S a b z) =
      arrayTransport (T.comp S) (T a * c) (T b * d) z := by
  funext f
  simp only [arrayTransport, MonoidHom.comp_apply, map_mul, mul_inv_rev, mul_assoc]
  rfl

section Native

variable {n : ℕ} (σ : Subst n)

/-- Actual ordered transport at full register level. -/
def indexedArrayOutcome (w : List (Overlap n × (ℕ × ℕ))) (z : FullArray (Fin n) G) :
    FullArray (Fin n) G :=
  arrayTransport (σ.orderedInflate w.length)
    (orderedWordElement (σ.indexedPrefixWord true w))
    (orderedWordElement (σ.indexedPrefixWord false w)) z

theorem indexedArrayOutcome_allReadings (w : List (Overlap n × (ℕ × ℕ)))
    (z : FreeGroup (Fin n)) :
    indexedArrayOutcome (G := G) σ w (allReadings z) =
      allReadings (σ.orderedIndexedOutcome w z) :=
  arrayTransport_allReadings _ _ _ _

theorem indexedArrayOutcome_append (u v : List (Overlap n × (ℕ × ℕ)))
    (z : FullArray (Fin n) G) :
    indexedArrayOutcome σ (u ++ v) z =
      indexedArrayOutcome σ v (indexedArrayOutcome σ u z) := by
  rw [indexedArrayOutcome, indexedArrayOutcome, indexedArrayOutcome, arrayTransport_comp]
  have hinflate : σ.orderedInflate (u ++ v).length =
      (σ.orderedInflate v.length).comp (σ.orderedInflate u.length) := by
    apply MonoidHom.ext
    intro a
    simpa only [List.length_append, MonoidHom.comp_apply] using σ.orderedInflate_add u.length v.length a
  rw [hinflate]
  simp only [σ.indexedPrefixWord_append, orderedWordElement_append, σ.orderedInflate_word]

end Native

section Separation

variable [DecidableEq A] [DecidableEq G]

/-- Fixed-position separation applies to every chain array, including
arrays that do not arise from any actual ordered word. -/
theorem arrayTransport_separated (step : A → G) (S : FreeGroup A →* FreeGroup A)
    (a b : FreeGroup A) (x y : List A) (z : FullArray A G)
    (hx : (readOrdered step (positiveWord x)).right = 1)
    (hn : wordChain step 1 x ≠
      wordChain step ((arrayTransport S a b z (readOrdered step)).right) y) :
    arrayTransport S (a * positiveWord x) (b * positiveWord y) z ≠ arrayTransport S a b z := by
  intro he
  let H := Register A G
  let f := readOrdered step
  let result : H := arrayTransport S a b z f
  have he' := congrFun he f
  simp only [arrayTransport, map_mul, mul_inv_rev, mul_assoc] at he'
  have rel : f (positiveWord x) * result = result * f (positiveWord y) := by
    have hh : (f (positiveWord x))⁻¹ * (result * f (positiveWord y)) = result := by
      simpa only [result, arrayTransport, mul_assoc] using he'
    have eq := congrArg (fun z => f (positiveWord x) * z) hh
    simpa only [← mul_assoc, mul_inv_cancel, one_mul] using eq.symm
  have hleft := congrArg (fun r : H => r.left.toAdd) rel
  change ((f (positiveWord x) * result).left).toAdd =
    ((result * f (positiveWord y)).left).toAdd at hleft
  rw [SemidirectProduct.mul_left, SemidirectProduct.mul_left, toAdd_mul, toAdd_mul,
    show (f (positiveWord x)).right = 1 from hx, map_one, MulAut.one_apply,
    show ((f (positiveWord x)).left).toAdd = wordChain step 1 x from chain_read_positive step x] at hleft
  change wordChain step 1 x + result.left.toAdd =
    result.left.toAdd + shift result.right ((f (positiveWord y)).left.toAdd) at hleft
  rw [show ((f (positiveWord y)).left).toAdd = wordChain step 1 y from chain_read_positive step y,
    shift_wordChain, mul_one, add_comm] at hleft
  exact hn (add_left_cancel hleft)

end Separation

section IndexedGraph

variable {n : ℕ} {V E : Type*} (σ : Subst n)

def indexedChainMotion (w : List (Overlap n × (ℕ × ℕ))) :
    ChainArray (Fin n) G →ₗ[ZMod 2] ChainArray (Fin n) G :=
  leftMotion (σ.orderedInflate w.length) (orderedWordElement (σ.indexedPrefixWord true w))

def indexedChainInput (w : List (Overlap n × (ℕ × ℕ))) (phase : PhaseArray (Fin n) G) :
    ChainArray (Fin n) G :=
  chainInput (σ.orderedInflate w.length) (orderedWordElement (σ.indexedPrefixWord true w))
    (orderedWordElement (σ.indexedPrefixWord false w)) phase

private theorem indexedArrayOutcome_assemble (w : List (Overlap n × (ℕ × ℕ)))
    (phase next : PhaseArray (Fin n) G) (x : ChainArray (Fin n) G)
    (h : positionArray (indexedArrayOutcome σ w (assemble phase 0)) = next) :
    indexedArrayOutcome σ w (assemble phase x) =
      assemble next (indexedChainMotion σ w x + indexedChainInput σ w phase) := by
  have hp : positionArray (indexedArrayOutcome σ w (assemble phase x)) = next :=
    (positionArray_transport _ _ _ (assemble phase x) (assemble phase 0) rfl).trans h
  have hc : chainArray (indexedArrayOutcome σ w (assemble phase x)) =
      indexedChainMotion σ w x + indexedChainInput σ w phase :=
    chainArray_transport_assemble _ _ _ phase x
  rw [← hp, ← hc, assemble_position_chain]

theorem indexedArrayOutcome_eq_affineRun (source target : E → V)
    (label : E → Overlap n × (ℕ × ℕ)) (phase : V → PhaseArray (Fin n) G)
    (consistent : ∀ e, positionArray (indexedArrayOutcome σ [label e]
      (assemble (phase (source e)) 0)) = phase (target e))
    {v t : V} {w : List E} (walk : Walk source target v w t) (x : ChainArray (Fin n) G) :
    indexedArrayOutcome σ (w.map label) (assemble (phase v) x) =
      assemble (phase t)
        (affineRun (fun e => indexedChainMotion σ [label e])
          (fun e => indexedChainInput σ [label e] (phase (source e))) w x) := by
  induction walk generalizing x with
  | nil =>
    funext f
    have hz : σ.orderedInflate 0 = MonoidHom.id (FreeGroup (Fin n)) := by
      simp [orderedInflate, iter, orderedWordElement, FreeGroup.lift_of_eq_id]
    simp [indexedArrayOutcome, arrayTransport, hz, indexedPrefixWord, orderedWordElement, affineRun]
  | @cons e es t walk ih =>
    change indexedArrayOutcome σ ([label e] ++ es.map label) (assemble (phase (source e)) x) = _
    rw [indexedArrayOutcome_append, indexedArrayOutcome_assemble _ _ _ _ _ (consistent e)]
    exact ih _

/-- Representatives supplied by the ordered source determine the graph's
phase assignment as soon as their original count phases agree at each
target. No coherence of their edge-chain values is imposed. -/
theorem phase_consistency_of_ordered_lifts (source target : E → V)
    (label : E → Overlap n × (ℕ × ℕ)) (z : V → FreeGroup (Fin n))
    (counts : ∀ e (f : FreeGroup (Fin n) →* Register (Fin n) G),
      (f (σ.orderedIndexedOutcome [label e] (z (source e)))).right =
        (f (z (target e))).right) :
    ∀ e, positionArray (indexedArrayOutcome (G := G) σ [label e]
      (assemble (positionArray (allReadings (z (source e)))) 0)) =
        positionArray (allReadings (z (target e))) := by
  intro e
  have hp : positionArray (indexedArrayOutcome (G := G) σ [label e]
      (assemble (positionArray (allReadings (z (source e)))) 0)) =
      positionArray (indexedArrayOutcome (G := G) σ [label e] (allReadings (z (source e)))) :=
    positionArray_transport _ _ _ _ _ rfl
  rw [hp, indexedArrayOutcome_allReadings]
  exact funext (counts e)

/-- Literal separated periods rule out a register gauge on the whole
indexed graph and force a balanced dual edge current. -/
theorem indexed_edge_obstruction [DecidableEq G] (source target : E → V)
    (label : E → Overlap n × (ℕ × ℕ)) (phase : V → PhaseArray (Fin n) G)
    (consistent : ∀ e, positionArray (indexedArrayOutcome σ [label e]
      (assemble (phase (source e)) 0)) = phase (target e))
    {root : V} {u v : List E} (hu : Walk source target root u root)
    (hv : Walk source target root v root) (hlen : u.length = v.length)
    (step : Fin n → G) (x y : List (Fin n))
    (hplus : σ.indexedPrefixWord true (v.map label) = σ.indexedPrefixWord true (u.map label) ++ x)
    (hminus : σ.indexedPrefixWord false (v.map label) = σ.indexedPrefixWord false (u.map label) ++ y)
    (hx : (readOrdered step (positiveWord x)).right = 1)
    (hn : wordChain step 1 x ≠ wordChain step (phase root (readOrdered step)) y) :
    let L (e : E) := indexedChainMotion (G := G) σ [label e]
    let c (e : E) := indexedChainInput σ [label e] (phase (source e))
    ∃ current : (E → ChainArray (Fin n) G) →ₗ[ZMod 2] ZMod 2,
      current.comp (originBoundary source target L) = 0 ∧ current c = 1 := by
  dsimp only
  apply edge_obstruction_of_uniform_return_separation _ _ hu hv
  intro value he
  have hU := indexedArrayOutcome_eq_affineRun σ source target label phase consistent hu value
  have hV := indexedArrayOutcome_eq_affineRun σ source target label phase consistent hv value
  have hf : indexedArrayOutcome σ (v.map label) (assemble (phase root) value) =
      indexedArrayOutcome σ (u.map label) (assemble (phase root) value) :=
    hV.trans ((congrArg (assemble (phase root)) he.symm).trans hU.symm)
  have hr : (indexedArrayOutcome σ (u.map label) (assemble (phase root) value)
      (readOrdered step)).right = phase root (readOrdered step) := by
    rw [hU]
    rfl
  unfold indexedArrayOutcome at hf hr
  simp only [List.length_map, ← hlen, hplus, hminus, orderedWordElement_append] at hf
  apply arrayTransport_separated step (σ.orderedInflate u.length)
    (orderedWordElement (σ.indexedPrefixWord true (u.map label)))
    (orderedWordElement (σ.indexedPrefixWord false (u.map label))) x y
    (assemble (phase root) value) hx _ hf
  rw [show (arrayTransport (σ.orderedInflate u.length)
    (orderedWordElement (σ.indexedPrefixWord true (u.map label)))
    (orderedWordElement (σ.indexedPrefixWord false (u.map label)))
    (assemble (phase root) value) (readOrdered step)).right = _ by
      simpa only [List.length_map] using hr]
  exact hn

end IndexedGraph

end PisotSpec.Subst.FiniteReturnChain
