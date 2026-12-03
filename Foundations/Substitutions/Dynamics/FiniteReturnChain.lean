import Foundations.Substitutions.Dynamics.IndexedReturnWords

/-! Parity of directed occurrence edges, carried together with their position
in a finite abelian quotient. The base group can be chosen from the native
count lattice and refined to a substitution-compatible quotient. -/

namespace PisotSpec.Subst.FiniteReturnChain

variable {A G : Type*} [Group G]

abbrev Chain (A G : Type*) := G × A → ZMod 2

def shift (g : G) (c : Chain A G) : Chain A G :=
  fun x => c (g⁻¹ * x.1, x.2)

def shiftAut (g : G) : MulAut (Multiplicative (Chain A G)) where
  toFun c := Multiplicative.ofAdd (shift g c.toAdd)
  invFun c := Multiplicative.ofAdd (shift g⁻¹ c.toAdd)
  left_inv c := by
    apply Multiplicative.toAdd.injective
    funext x
    change c.toAdd (g⁻¹ * ((g⁻¹)⁻¹ * x.1), x.2) = c.toAdd x
    simp
  right_inv c := by
    apply Multiplicative.toAdd.injective
    funext x
    change c.toAdd ((g⁻¹)⁻¹ * (g⁻¹ * x.1), x.2) = c.toAdd x
    simp
  map_mul' _ _ := rfl

def shiftAction : G →* MulAut (Multiplicative (Chain A G)) where
  toFun := shiftAut
  map_one' := by
    apply DFunLike.ext
    intro c
    apply Multiplicative.toAdd.injective
    funext x
    change c.toAdd ((1 : G)⁻¹ * x.1, x.2) = c.toAdd x
    simp
  map_mul' g h := by
    apply DFunLike.ext
    intro c
    apply Multiplicative.toAdd.injective
    funext x
    change c.toAdd ((g * h)⁻¹ * x.1, x.2) = c.toAdd (h⁻¹ * (g⁻¹ * x.1), x.2)
    simp [mul_assoc]

abbrev Register (A G : Type*) [Group G] :=
  SemidirectProduct (Multiplicative (Chain A G)) G (shiftAction (A := A))

instance [Finite A] [Finite G] : Finite (Register A G) :=
  Finite.of_injective (fun x => (x.left, x.right))
    (fun _ _ h => SemidirectProduct.ext (congrArg Prod.fst h) (congrArg Prod.snd h))

section Words

variable [DecidableEq A] [DecidableEq G]

/-- The parity of directed, labelled edges traversed by a literal word. -/
def wordChain (step : A → G) (g : G) : List A → Chain A G
  | [] => 0
  | a :: w => Pi.single (g, a) 1 + wordChain step (g * step a) w

private theorem shift_single (g s : G) (a : A) :
    shift g (Pi.single (s, a) (1 : ZMod 2)) = Pi.single (g * s, a) 1 := by
  ext x
  rcases x with ⟨q, b⟩
  have he : (g⁻¹ * q, b) = (s, a) ↔ (q, b) = (g * s, a) := by
    simp [Prod.mk.injEq, inv_mul_eq_iff_eq_mul]
  by_cases h : (q, b) = (g * s, a) <;>
    simp [shift, Pi.single_apply, h, show ((g⁻¹ * q, b) = (s, a)) = ((q, b) = (g * s, a))
      from propext he]

theorem shift_wordChain (step : A → G) (g s : G) (w : List A) :
    shift g (wordChain step s w) = wordChain step (g * s) w := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih =>
    simp only [wordChain, show ∀ c d : Chain A G, shift g (c + d) = shift g c + shift g d
      from fun _ _ => rfl, shift_single, ih, mul_assoc]

def letterRegister (step : A → G) (a : A) : Register A G :=
  ⟨Multiplicative.ofAdd (Pi.single (1, a) 1), step a⟩

def readOrdered (step : A → G) : FreeGroup A →* Register A G :=
  FreeGroup.lift (letterRegister step)

def positiveWord (w : List A) : FreeGroup A := (w.map FreeGroup.of).prod

theorem chain_read_positive (step : A → G) (w : List A) :
    ((readOrdered step (positiveWord w)).left).toAdd = wordChain step 1 w := by
  induction w with
  | nil => simp [positiveWord, wordChain]
  | cons a w ih =>
    change ((readOrdered step (FreeGroup.of a * positiveWord w)).left).toAdd = _
    rw [map_mul, SemidirectProduct.mul_left, toAdd_mul]
    simp only [readOrdered, FreeGroup.lift_apply_of, letterRegister, wordChain, one_mul]
    change Pi.single (1, a) 1 + shift (step a) ((readOrdered step (positiveWord w)).left).toAdd = _
    rw [ih, shift_wordChain, mul_one]

/-- At a closed base cycle comparison, the intervening history's entire
edge chain cancels. The required phase is visible in the two literal
cycles alone. -/
theorem ordered_intertwines_iff_shifted_chains
    (step : A → G) (x y : List A) (d : FreeGroup A)
    (hx : (readOrdered step (positiveWord x)).right = 1)
    (hy : (readOrdered step (positiveWord y)).right = 1) :
    readOrdered step (positiveWord x) * readOrdered step d =
      readOrdered step d * readOrdered step (positiveWord y) ↔
      wordChain step 1 x = wordChain step (readOrdered step d).right y := by
  have chain_eq :=
    shift_wordChain step (readOrdered step d).right 1 y
  constructor
  · intro h
    have hleft := congrArg (fun r : Register A G => r.left.toAdd) h
    simp only [SemidirectProduct.mul_left, toAdd_mul, hx, map_one, MulAut.one_apply,
      chain_read_positive] at hleft
    change wordChain step 1 x + (readOrdered step d).left.toAdd =
      (readOrdered step d).left.toAdd + shift (readOrdered step d).right
        ((readOrdered step (positiveWord y)).left.toAdd) at hleft
    rw [chain_read_positive, chain_eq, mul_one, add_comm] at hleft
    exact add_left_cancel hleft
  · intro h
    apply SemidirectProduct.ext
    · apply Multiplicative.toAdd.injective
      simp only [SemidirectProduct.mul_left, toAdd_mul, hx, map_one, MulAut.one_apply,
        chain_read_positive]
      change wordChain step 1 x + (readOrdered step d).left.toAdd =
        (readOrdered step d).left.toAdd + shift (readOrdered step d).right
          ((readOrdered step (positiveWord y)).left.toAdd)
      rw [chain_read_positive, chain_eq, mul_one, h, add_comm]
    · simp [hx, hy]

/-- The finite register's base is the ordinary position readout. -/
theorem base_read (step : A → G) (d : FreeGroup A) :
    (readOrdered step d).right = FreeGroup.lift step d := by
  change (SemidirectProduct.rightHom.comp (readOrdered step)) d = _
  apply FreeGroup.lift_unique
  intro a
  simp [readOrdered, letterRegister]

end Words

/-- A difference of the shifted finite edge chains separates the native
ordered outputs, uniformly in the base word. -/
theorem orderedRelative_separated {n : ℕ} [DecidableEq G] (step : Fin n → G)
    (u v x y : List (Fin n)) (d : FreeGroup (Fin n))
    (hx : (readOrdered step (positiveWord x)).right = 1)
    (hy : (readOrdered step (positiveWord y)).right = 1)
    (hn : wordChain step 1 x ≠
      wordChain step (readOrdered step (orderedRelative u v d)).right y) :
    readOrdered step (orderedRelative (u ++ x) (v ++ y) d) ≠
      readOrdered step (orderedRelative u v d) := by
  intro he
  have hl :
      orderedRelative (u ++ x) (v ++ y) d =
        (positiveWord x)⁻¹ * orderedRelative u v d * positiveWord y := by
    simp [orderedRelative, positiveWord, orderedWordElement, List.prod_append, mul_inv_rev, mul_assoc]
  rw [hl, map_mul, map_mul, map_inv] at he
  have he' := congrArg (fun q => readOrdered step (positiveWord x) * q) he
  apply hn
  apply (ordered_intertwines_iff_shifted_chains step x y (orderedRelative u v d) hx hy).mp
  simpa only [← mul_assoc, mul_inv_cancel, one_mul] using he'.symm

section Lattice

variable {I : Type*}

/-- A sufficiently large congruence can identify only genuine multiples
of the period on the specified set of small differences. -/
theorem multiple_of_period_of_modular_alias (x v : I → ℤ) (j : I) (hj : x j ≠ 0)
    (N : ℤ) (hdvd : x j ∣ N)
    (hsmall : ∀ i, |x j * v i - x i * v j| < N)
    (halias : ∃ k : ℤ, ∃ z : I → ℤ, ∀ i, v i = k * x i + N * z i) :
    ∃ k : ℤ, ∀ i, v i = k * x i := by
  obtain ⟨t, ht⟩ := hdvd
  obtain ⟨k, z, hz⟩ := halias
  have hj' : v j = (k + t * z j) * x j := by
    rw [hz j, ht]
    ring
  refine ⟨k + t * z j, fun i => ?_⟩
  have hdiv : N ∣ x j * v i - x i * v j := by
    refine ⟨x j * z i - x i * z j, ?_⟩
    rw [hz i, hz j]
    ring
  have hzero := Int.eq_zero_of_abs_lt_dvd hdiv (hsmall i)
  apply mul_left_cancel₀ hj
  rw [sub_eq_zero.mp hzero, hj']
  ring

/-- One modulus works simultaneously on an arbitrary specified finite
set of prefix differences. -/
theorem exists_modulus_preserving_period [Fintype I] (x : I → ℤ) (j : I) (hj : x j ≠ 0)
    (differences : Finset (I → ℤ)) :
    ∃ N : ℤ, 0 < N ∧ x j ∣ N ∧
      ∀ v ∈ differences,
        (∃ k : ℤ, ∃ z : I → ℤ, ∀ i, v i = k * x i + N * z i) ↔
          ∃ k : ℤ, ∀ i, v i = k * x i := by
  let mass (v : I → ℤ) : ℤ := ∑ i, |x j * v i - x i * v j|
  let B := 1 + ∑ v ∈ differences, mass v
  let N := |x j| * B
  have hx : 0 < |x j| := abs_pos.mpr hj
  have hB : 0 < B := by
    dsimp [B, mass]
    positivity
  have hd : x j ∣ |x j| := by
    rcases abs_choice (x j) with h | h
    · rw [h]
    · rw [h]; exact dvd_neg.mpr dvd_rfl
  have hBN : B ≤ N := le_mul_of_one_le_left hB.le (by omega)
  refine ⟨N, mul_pos hx hB, dvd_mul_of_dvd_left hd B, fun v hv => ?_⟩
  constructor
  · apply multiple_of_period_of_modular_alias x v j hj N (dvd_mul_of_dvd_left hd B)
    intro i
    have h₁ : |x j * v i - x i * v j| ≤ ∑ k, |x j * v k - x k * v j| :=
      Finset.single_le_sum (f := fun k => |x j * v k - x k * v j|)
        (fun k _ => abs_nonneg _) (Finset.mem_univ i)
    have hm (u : I → ℤ) : 0 ≤ mass u := by
      unfold mass
      exact Finset.sum_nonneg (fun k _ => abs_nonneg (x j * u k - x k * u j))
    have h₂ : mass v ≤ ∑ u ∈ differences, mass u :=
      Finset.single_le_sum (f := mass) (fun u _ => hm u) hv
    have hlt : |x j * v i - x i * v j| < B :=
      (h₁.trans h₂).trans_lt (lt_add_of_pos_left _ zero_lt_one)
    exact hlt.trans_le hBN
  · rintro ⟨k, hk⟩
    exact ⟨k, 0, fun i => by simpa using hk i⟩

end Lattice

section Refinement

variable {H : Type*} [Group H]

/-- Recording all evaluations into the same finite group makes the
kernel stable under substitution by precomposition. -/
def allReadings (d : FreeGroup A) : (FreeGroup A →* H) → H :=
  fun f => f d

instance [Finite A] [Finite H] : Finite (FreeGroup A →* H) :=
  Finite.of_equiv (A → H) FreeGroup.lift

theorem allReadings_map (S : FreeGroup A →* FreeGroup A) (d : FreeGroup A)
    (f : FreeGroup A →* H) :
    allReadings (S d) f = allReadings d (f.comp S) := rfl

theorem allReadings_mul (u v : FreeGroup A) (f : FreeGroup A →* H) :
    allReadings (u * v) f = allReadings u f * allReadings v f :=
  f.map_mul u v

theorem allReadings_inv (u : FreeGroup A) (f : FreeGroup A →* H) :
    allReadings u⁻¹ f = (allReadings u f)⁻¹ :=
  f.map_inv u

end Refinement

section FibreMotion

/-- All finite edge-chain entries of the substitution-stable register. -/
abbrev ChainArray (A G : Type*) [Group G] :=
  (FreeGroup A →* Register A G) → Chain A G

def leftDifference (g h : FreeGroup A) : ChainArray A G :=
  fun f => (f g).left.toAdd - (f h).left.toAdd

/-- The homogeneous action on differences of ordered histories with the
same original count coordinate. Substitution reindexes the evaluations
and the plus prefix translates the edge positions. -/
def leftMotion (S : FreeGroup A →* FreeGroup A) (plus : FreeGroup A) :
    ChainArray A G →ₗ[ZMod 2] ChainArray A G where
  toFun c f := shift (f plus).right⁻¹ (c (f.comp S))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem leftDifference_twoSided (S : FreeGroup A →* FreeGroup A)
    (a b g h : FreeGroup A)
    (same : ∀ f : FreeGroup A →* Register A G, (f g).right = (f h).right) :
    leftDifference (G := G) (a⁻¹ * S g * b) (a⁻¹ * S h * b) =
      leftMotion S a (leftDifference g h) := by
  funext f x
  have same' : (f (S g)).right = (f (S h)).right := same (f.comp S)
  simp only [leftDifference, leftMotion, Pi.sub_apply,
    map_mul, map_inv, SemidirectProduct.mul_left, SemidirectProduct.mul_right,
    SemidirectProduct.inv_left, SemidirectProduct.inv_right, toAdd_mul, toAdd_inv]
  rw [same']
  simp only [← (shiftAction (A := A)).map_inv, ← (shiftAction (A := A)).map_mul,
    Pi.add_apply, Pi.neg_apply]
  change -(shift (f a).right⁻¹ (f a).left.toAdd) x +
      shift (f a).right⁻¹ (f (S g)).left.toAdd x +
      shift ((f a).right⁻¹ * (f (S h)).right) (f b).left.toAdd x -
    (-(shift (f a).right⁻¹ (f a).left.toAdd) x +
      shift (f a).right⁻¹ (f (S h)).left.toAdd x +
      shift ((f a).right⁻¹ * (f (S h)).right) (f b).left.toAdd x) =
    shift (f a).right⁻¹ (fun y => (f (S g)).left.toAdd y - (f (S h)).left.toAdd y) x
  unfold shift
  abel

end FibreMotion

end PisotSpec.Subst.FiniteReturnChain
