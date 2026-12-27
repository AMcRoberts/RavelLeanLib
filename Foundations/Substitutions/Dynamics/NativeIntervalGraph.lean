import Foundations.Substitutions.Dynamics.NativeIntervalCharge
import Foundations.Substitutions.ComponentActions.IrreducibleOperator

/-! Aggregate the complete indexed native children on an ACTUAL closed
original-coordinate set. Occurrence multiplicities are retained. No extra
original factor is inferred from the auxiliary graph. -/
namespace PisotSpec

open PairedOccurrenceEnumeration
variable {n : ℕ}

def OriginalClosed (sigma : Subst n) (ell : Fin n → ℝ) (V : Set (OriginalOverlap n)) : Prop :=
  ∀ v∈V, ∀ (j k : ℕ) (hj : j<(sigma.img v.1).length) (hk : k<(sigma.img v.2.1).length),
    Subst.IsOverlap ell (originalProjection ell (originalChild sigma v j k hj hk)) →
      originalChild sigma v j k hj hk∈V

def occurrencePairs (sigma : Subst n) (v : OriginalOverlap n) : List (ℕ × ℕ) :=
  (List.range (sigma.img v.1).length).flatMap fun j =>
    (List.range (sigma.img v.2.1).length).map fun k => (j,k)

noncomputable def originalChildOption (sigma : Subst n) (ell : Fin n → ℝ)
    (V : Set (OriginalOverlap n)) (closed : OriginalClosed sigma ell V)
    (v : V) (jk : ℕ × ℕ) : Option V := by
  classical
  exact if hj : jk.1<(sigma.img v.val.1).length then
    if hk : jk.2<(sigma.img v.val.2.1).length then
      if overlap : Subst.IsOverlap ell
          (originalProjection ell (originalChild sigma v.val jk.1 jk.2 hj hk)) then
        some ⟨originalChild sigma v.val jk.1 jk.2 hj hk,
          closed v.val v.property jk.1 jk.2 hj hk overlap⟩
      else none
    else none
  else none

noncomputable def originalChildren (sigma : Subst n) (ell : Fin n → ℝ)
    (V : Set (OriginalOverlap n)) (closed : OriginalClosed sigma ell V) (v : V) : List V :=
  (occurrencePairs sigma v.val).filterMap (originalChildOption sigma ell V closed v)

/-- The retained index table is authoritative. The count matrix below
is a projection of this table, not a replacement for its edge identities. -/
noncomputable def originalIndexedChildren (sigma : Subst n) (ell : Fin n → ℝ)
    (V : Set (OriginalOverlap n)) (closed : OriginalClosed sigma ell V) (v : V) :
    List ((ℕ × ℕ) × V) :=
  (occurrencePairs sigma v.val).filterMap fun jk =>
    (originalChildOption sigma ell V closed v jk).map fun t => (jk,t)

theorem originalIndexedChildren_targets (sigma : Subst n) (ell : Fin n → ℝ)
    (V : Set (OriginalOverlap n)) (closed : OriginalClosed sigma ell V) (v : V) :
    (originalIndexedChildren sigma ell V closed v).map Prod.snd=
      originalChildren sigma ell V closed v := by
  have table (xs : List (ℕ × ℕ)) :
      (xs.filterMap (fun jk => (originalChildOption sigma ell V closed v jk).map
        (fun t => (jk,t)))).map Prod.snd=
      xs.filterMap (originalChildOption sigma ell V closed v) := by
    induction xs with
    | nil => rfl
    | cons jk xs ih =>
      cases h : originalChildOption sigma ell V closed v jk <;> simp [h,ih]
  exact table _

theorem originalChildOption_charge_observed (sigma : Subst n)
    (beta : ℝ) (ell : Fin n → ℝ)
    (V : Set (OriginalOverlap n)) (closed : OriginalClosed sigma ell V)
    (v : V) (jk : ℕ × ℕ) :
    (((originalChildOption sigma ell V closed v jk).toList).map
      (fun t => Lam ell (originalIntervalCharge ell t.val))).sum = Lam ell (rawIntervalCharge sigma ell v.val jk) := by
  classical
  unfold originalChildOption
  split_ifs with hj hk overlap
  · simp only [Option.toList_some,List.map_singleton,List.sum_singleton]
    rw [rawIntervalCharge_normalize sigma ell v.val jk.1 jk.2 hj hk]
  · simp only [Option.toList_none,List.map_nil,List.sum_nil]
    rw [rawIntervalCharge_normalize sigma ell v.val jk.1 jk.2 hj hk,
      originalIntervalCharge_observed_zero_of_nonoverlap sigma beta ell _ overlap]
  · have ha := List.getElem?_eq_getElem hj
    have hb := List.getElem?_eq_none (Nat.le_of_not_gt hk)
    simp [rawIntervalCharge,ha,hb,Lam]
  · have ha := List.getElem?_eq_none (Nat.le_of_not_gt hj)
    simp [rawIntervalCharge,ha,Lam]

theorem originalChildren_charge_sum_observed (sigma : Subst n)
    (beta : ℝ) (beta_nonnegative : 0≤beta) (ell : Fin n → ℝ)
    (lengths : sigma.LengthVec beta ell) (V : Set (OriginalOverlap n))
    (closed : OriginalClosed sigma ell V) (v : V) :
    ((originalChildren sigma ell V closed v).map (fun t => Lam ell (originalIntervalCharge ell t.val))).sum =
      beta * Lam ell (originalIntervalCharge ell v.val) := by
  have sum (xs : List (ℕ × ℕ)) :
      ((xs.filterMap (originalChildOption sigma ell V closed v)).map
        (fun t => Lam ell (originalIntervalCharge ell t.val))).sum =
      (xs.map (fun jk => Lam ell (rawIntervalCharge sigma ell v.val jk))).sum := by
    induction xs with
    | nil => rfl
    | cons jk xs ih =>
      have term := originalChildOption_charge_observed sigma beta ell V closed v jk
      cases h : originalChildOption sigma ell V closed v jk with
      | none =>
        simp only [h,Option.toList_none,List.map_nil,List.sum_nil] at term
        simp only [List.filterMap_cons,h,List.map_cons,List.sum_cons,ih]
        rw [← term,zero_add]
      | some t =>
        simp only [h,Option.toList_some,List.map_singleton,List.sum_singleton] at term
        simp only [List.filterMap_cons,h,List.map_cons,List.sum_cons,ih]
        rw [term]
  rw [originalChildren,sum]
  change ((occurrencePairs sigma v.val).map (Lam ell ∘ rawIntervalCharge sigma ell v.val)).sum = _
  rw [← List.map_map, ← Lam_list_sum]
  exact original_interval_conservation_observed sigma beta beta_nonnegative ell lengths v.val

theorem originalChildOption_charge (sigma : Subst n)
    (beta : ℝ) (ell : Fin n → ℝ) (faithful : Function.Injective (Lam ell))
    (V : Set (OriginalOverlap n)) (closed : OriginalClosed sigma ell V)
    (v : V) (jk : ℕ × ℕ) :
    (((originalChildOption sigma ell V closed v jk).toList).map
      (fun t => originalIntervalCharge ell t.val)).sum=rawIntervalCharge sigma ell v.val jk := by
  apply faithful
  rw [Lam_list_sum, List.map_map]
  exact originalChildOption_charge_observed sigma beta ell V closed v jk

theorem originalChildren_charge_sum (sigma : Subst n)
    (beta : ℝ) (beta_nonnegative : 0≤beta) (ell : Fin n → ℝ)
    (lengths : sigma.LengthVec beta ell)
    (faithful : Function.Injective (Lam ell)) (V : Set (OriginalOverlap n))
    (closed : OriginalClosed sigma ell V) (v : V) :
    ((originalChildren sigma ell V closed v).map (fun t => originalIntervalCharge ell t.val)).sum=
      (sigma.mat.map (Int.castRingHom ℚ)).mulVec (originalIntervalCharge ell v.val) := by
  apply faithful
  rw [Lam_list_sum, List.map_map, Lam_mulVec sigma.mat beta ell lengths.2]
  exact originalChildren_charge_sum_observed sigma beta beta_nonnegative ell lengths V closed v

noncomputable def originalGraphTransfer (sigma : Subst n) (ell : Fin n → ℝ)
    (V : Set (OriginalOverlap n)) (closed : OriginalClosed sigma ell V) :
    Module.End ℚ (V → ℚ) where
  toFun f v := ((originalChildren sigma ell V closed v).map f).sum
  map_add' f g := by
    funext v
    change (List.map (fun t => f t+g t) _).sum=_
    exact List.sum_map_add
  map_smul' c f := by
    funext v
    change (List.map (fun t => c*f t) _).sum=_
    exact List.sum_map_mul_left _ _ _

noncomputable def intervalObservation (ell : Fin n → ℝ) (V : Set (OriginalOverlap n)) :
    (Fin n → ℚ) →ₗ[ℚ] (V → ℚ) where
  toFun x v := dotProduct (originalIntervalCharge ell v.val) x
  map_add' x y := by funext v; exact dotProduct_add _ _ _
  map_smul' c x := by funext v; exact dotProduct_smul _ _ _

theorem intervalObservation_intertwines (sigma : Subst n)
    (beta : ℝ) (beta_nonnegative : 0≤beta) (ell : Fin n → ℝ)
    (lengths : sigma.LengthVec beta ell)
    (faithful : Function.Injective (Lam ell)) (V : Set (OriginalOverlap n))
    (closed : OriginalClosed sigma ell V) (x : Fin n → ℚ) :
    intervalObservation ell V ((sigma.mat.map (Int.castRingHom ℚ)).transpose.mulVec x)=
      originalGraphTransfer sigma ell V closed (intervalObservation ell V x) := by
  funext v
  have dual (C : Fin n → ℚ) :
      dotProduct C ((sigma.mat.map (Int.castRingHom ℚ)).transpose.mulVec x)=
        dotProduct ((sigma.mat.map (Int.castRingHom ℚ)).mulVec C) x := by
    simp only [dotProduct,Matrix.mulVec,Matrix.transpose_apply,Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have sum (xs : List V) :
      dotProduct ((xs.map (fun t => originalIntervalCharge ell t.val)).sum) x=
        (xs.map (fun t => dotProduct (originalIntervalCharge ell t.val) x)).sum := by
    induction xs with
    | nil => simp
    | cons t xs ih => simp only [List.map_cons,List.sum_cons,add_dotProduct,ih]
  change dotProduct (originalIntervalCharge ell v.val)
    ((sigma.mat.map (Int.castRingHom ℚ)).transpose.mulVec x)=
      ((originalChildren sigma ell V closed v).map
        (fun t => dotProduct (originalIntervalCharge ell t.val) x)).sum
  rw [dual,← originalChildren_charge_sum sigma beta beta_nonnegative ell lengths faithful V closed v,sum]

theorem intervalObservation_nonzero (sigma : Subst n) (beta : ℝ)
    (ell : Fin n → ℝ) (lengths : sigma.LengthVec beta ell)
    (V : Set (OriginalOverlap n)) (nonempty : V.Nonempty)
    (legal : ∀ v∈V, Subst.IsOverlap ell (originalProjection ell v)) :
    intervalObservation ell V≠0 := by
  obtain ⟨v,hv⟩ := nonempty
  have charge := originalIntervalCharge_nonzero sigma beta ell lengths v (legal v hv)
  intro zero
  apply charge
  funext a
  have h := congrArg (fun f : (Fin n → ℚ) →ₗ[ℚ] (V → ℚ) => f (Pi.single a 1) ⟨v,hv⟩) zero
  simpa [intervalObservation,dotProduct,Pi.single_apply] using h

theorem intervalObservation_injective (sigma : Subst n)
    (irreducible : Irreducible (sigma.mat.charpoly.map (Int.castRingHom ℚ)))
    (beta : ℝ) (beta_nonnegative : 0≤beta) (ell : Fin n → ℝ)
    (lengths : sigma.LengthVec beta ell) (V : Set (OriginalOverlap n))
    (nonempty : V.Nonempty) (legal : ∀ v∈V, Subst.IsOverlap ell (originalProjection ell v))
    (closed : OriginalClosed sigma ell V) : Function.Injective (intervalObservation ell V) := by
  have faithful := Lam_injective_of_irreducible sigma irreducible beta ell lengths
  apply Foundations.Substitutions.ComponentActions.intertwiner_injective_of_irreducible_charpoly
    (sigma.mat.map (Int.castRingHom ℚ)).transpose.mulVecLin
    (originalGraphTransfer sigma ell V closed) (intervalObservation ell V)
    (intervalObservation_nonzero sigma beta ell lengths V nonempty legal)
    (intervalObservation_intertwines sigma beta beta_nonnegative ell lengths faithful V closed)
  simpa only [Matrix.charpoly_mulVecLin,Matrix.charpoly_transpose,Matrix.charpoly_map] using irreducible

noncomputable def originalGraphMatrix (sigma : Subst n) (ell : Fin n → ℝ)
    (V : Set (OriginalOverlap n)) (closed : OriginalClosed sigma ell V) : Matrix V V ℤ := by
  classical
  exact fun v t => ((originalChildren sigma ell V closed v).count t : ℤ)

theorem list_weighted_count {X : Type*} [Fintype X] [BEq X] [LawfulBEq X]
    (xs : List X) (f : X → ℚ) :
    (∑ t, (xs.count t : ℚ)*f t)=(xs.map f).sum := by
  classical
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have counts (t : X) : ((a::xs).count t : ℚ)=
        (xs.count t : ℚ)+(if a=t then 1 else 0) := by
      by_cases h : a=t
      · simp [h]
      · simp [h]
    simp_rw [counts,add_mul]
    rw [Finset.sum_add_distrib,ih]
    simp [add_comm]

theorem originalGraphMatrix_transfer (sigma : Subst n) (ell : Fin n → ℝ)
    (V : Set (OriginalOverlap n)) [Fintype V] (closed : OriginalClosed sigma ell V) :
    ((originalGraphMatrix sigma ell V closed).map (Int.castRingHom ℚ)).mulVecLin=
      originalGraphTransfer sigma ell V closed := by
  classical
  apply LinearMap.ext
  intro f
  funext v
  change (∑ t, (((originalChildren sigma ell V closed v).count t : ℤ) : ℚ)*f t)=_
  simpa [List.count_eq_countP,beq_eq_decide,originalGraphTransfer] using
    list_weighted_count (X := V) (originalChildren sigma ell V closed v) f

theorem list_weighted_count_real {X : Type*} [Fintype X] [BEq X] [LawfulBEq X]
    (xs : List X) (f : X → ℝ) :
    (∑ t, (xs.count t : ℝ)*f t)=(xs.map f).sum := by
  classical
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have counts (t : X) : ((a::xs).count t : ℝ)=
        (xs.count t : ℝ)+(if a=t then 1 else 0) := by
      by_cases h : a=t
      · simp [h]
      · simp [h]
    simp_rw [counts,add_mul]
    rw [Finset.sum_add_distrib,ih]
    simp [add_comm]

/-- **Every source, no spectral hypothesis.** The observed interval masses are a real
`β`-eigenvector of the complete indexed overlap matrix. -/
theorem originalGraph_observed_eigen (sigma : Subst n) (beta : ℝ) (beta_nonnegative : 0≤beta)
    (ell : Fin n → ℝ) (lengths : sigma.LengthVec beta ell) (V : Set (OriginalOverlap n))
    [Fintype V] (closed : OriginalClosed sigma ell V) :
    ((originalGraphMatrix sigma ell V closed).map (Int.castRingHom ℝ)).mulVec
        (fun v : V => Lam ell (originalIntervalCharge ell v.val)) =
      beta • (fun v : V => Lam ell (originalIntervalCharge ell v.val)) := by
  classical
  funext v
  change (∑ t, (((originalChildren sigma ell V closed v).count t : ℤ) : ℝ) *
      Lam ell (originalIntervalCharge ell t.val)) = beta * Lam ell (originalIntervalCharge ell v.val)
  rw [← originalChildren_charge_sum_observed sigma beta beta_nonnegative ell lengths V closed v]
  simpa [List.count_eq_countP,beq_eq_decide] using
    list_weighted_count_real (X := V) (originalChildren sigma ell V closed v)
      (fun t => Lam ell (originalIntervalCharge ell t.val))

/-- **Every source, no spectral hypothesis.** The minimal polynomial of `β` over `ℚ`
divides the characteristic polynomial of the complete indexed overlap matrix of every
nonempty legal closed original-coordinate set. Under original irreducibility the minimal
polynomial is the original characteristic polynomial
(`original_graph_charpoly_divisibility`). -/
theorem minpoly_dvd_originalGraph_charpoly (sigma : Subst n) (beta : ℝ)
    (beta_nonnegative : 0≤beta) (ell : Fin n → ℝ) (lengths : sigma.LengthVec beta ell)
    (V : Set (OriginalOverlap n)) [Fintype V] (nonempty : V.Nonempty)
    (legal : ∀ v∈V, Subst.IsOverlap ell (originalProjection ell v))
    (closed : OriginalClosed sigma ell V) :
    minpoly ℚ beta ∣ (originalGraphMatrix sigma ell V closed).charpoly.map (Int.castRingHom ℚ) := by
  classical
  set G := originalGraphMatrix sigma ell V closed
  set x : V → ℝ := fun v => Lam ell (originalIntervalCharge ell v.val) with hx
  have eig := originalGraph_observed_eigen sigma beta beta_nonnegative ell lengths V closed
  obtain ⟨v,hv⟩ := nonempty
  have x0 : x ≠ 0 := by
    intro h
    have p := originalIntervalCharge_observed_pos sigma beta ell lengths v (legal v hv)
    have e := congrFun h ⟨v,hv⟩
    simp only [hx, Pi.zero_apply] at e
    linarith
  have hdet : (Matrix.scalar V beta - G.map (Int.castRingHom ℝ)).det = 0 := by
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    refine ⟨x, x0, ?_⟩
    rw [Matrix.sub_mulVec, eig]
    ext i
    simp [hx, Matrix.scalar_apply]
  have root : Polynomial.aeval beta (G.charpoly.map (Int.castRingHom ℚ)) = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, Polynomial.map_map,
      RingHom.ext_int ((algebraMap ℚ ℝ).comp (Int.castRingHom ℚ)) (Int.castRingHom ℝ),
      ← Matrix.charpoly_map, Matrix.eval_charpoly]
    exact hdet
  exact minpoly.dvd ℚ beta root

/-- **Every source, no spectral hypothesis.** A nonempty legal closed original-coordinate
set has at least `deg β` states. Under original irreducibility `deg β = n`
(`original_graph_state_bound`). -/
theorem minpoly_natDegree_le_states (sigma : Subst n) (beta : ℝ)
    (beta_nonnegative : 0≤beta) (ell : Fin n → ℝ) (lengths : sigma.LengthVec beta ell)
    (V : Set (OriginalOverlap n)) (finite : V.Finite) (nonempty : V.Nonempty)
    (legal : ∀ v∈V, Subst.IsOverlap ell (originalProjection ell v))
    (closed : OriginalClosed sigma ell V) :
    (minpoly ℚ beta).natDegree ≤ V.ncard := by
  let : Fintype V := finite.fintype
  have d := minpoly_dvd_originalGraph_charpoly sigma beta beta_nonnegative ell lengths V
    nonempty legal closed
  have mon := (Matrix.charpoly_monic (originalGraphMatrix sigma ell V closed)).map
    (Int.castRingHom ℚ)
  have le := Polynomial.natDegree_le_of_dvd d mon.ne_zero
  rw [(Matrix.charpoly_monic _).natDegree_map, Matrix.charpoly_natDegree_eq_dim] at le
  simpa [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] using le

/-- The Perron root is a root of the original characteristic polynomial (any letter
witnesses a nonzero left eigenvector). -/
theorem original_charpoly_aeval_beta (sigma : Subst n) (beta : ℝ) (ell : Fin n → ℝ)
    (lengths : sigma.LengthVec beta ell) (a : Fin n) :
    Polynomial.aeval beta (sigma.mat.charpoly.map (Int.castRingHom ℚ)) = 0 := by
  have ne : ell ≠ 0 := fun h => by have := lengths.1 a; rw [h] at this; simp at this
  have hdet : (Matrix.scalar (Fin n) beta - sigma.mat.map (Int.castRingHom ℝ)).det = 0 := by
    apply Matrix.exists_vecMul_eq_zero_iff.mp
    refine ⟨ell, ne, ?_⟩
    funext b
    have hb := lengths.2 b
    rw [Matrix.vecMul_sub, Pi.sub_apply, Matrix.scalar_apply, Matrix.vecMul_diagonal]
    simp only [Pi.zero_apply, Matrix.vecMul, dotProduct, Matrix.map_apply, eq_intCast]
    linarith [hb]
  rw [Polynomial.aeval_def, ← Polynomial.eval_map, Polynomial.map_map,
    RingHom.ext_int ((algebraMap ℚ ℝ).comp (Int.castRingHom ℚ)) (Int.castRingHom ℝ),
    ← Matrix.charpoly_map, Matrix.eval_charpoly]
  exact hdet

/-- Under original irreducibility the minimal polynomial of `β` IS the original
characteristic polynomial; this is the only place irreducibility enters below. -/
theorem minpoly_eq_original_of_irreducible (sigma : Subst n)
    (irreducible : Irreducible (sigma.mat.charpoly.map (Int.castRingHom ℚ)))
    (beta : ℝ) (ell : Fin n → ℝ) (lengths : sigma.LengthVec beta ell) (a : Fin n) :
    minpoly ℚ beta = sigma.mat.charpoly.map (Int.castRingHom ℚ) :=
  (minpoly.eq_of_irreducible_of_monic irreducible
    (original_charpoly_aeval_beta sigma beta ell lengths a)
    ((Matrix.charpoly_monic _).map _)).symm

theorem original_graph_state_bound (sigma : Subst n)
    (irreducible : Irreducible (sigma.mat.charpoly.map (Int.castRingHom ℚ)))
    (beta : ℝ) (beta_nonnegative : 0≤beta) (ell : Fin n → ℝ)
    (lengths : sigma.LengthVec beta ell) (V : Set (OriginalOverlap n))
    (finite : V.Finite) (nonempty : V.Nonempty)
    (legal : ∀ v∈V, Subst.IsOverlap ell (originalProjection ell v))
    (closed : OriginalClosed sigma ell V) : n≤V.ncard := by
  obtain ⟨v,hv⟩ := nonempty
  have le := minpoly_natDegree_le_states sigma beta beta_nonnegative ell lengths V finite
    ⟨v,hv⟩ legal closed
  rwa [minpoly_eq_original_of_irreducible sigma irreducible beta ell lengths v.1,
    (Matrix.charpoly_monic _).natDegree_map, Matrix.charpoly_natDegree_eq_dim,
    Fintype.card_fin] at le

/-- Polynomial naturality is proved from the actual intertwiner. -/
theorem intervalObservation_polynomial (sigma : Subst n)
    (beta : ℝ) (beta_nonnegative : 0≤beta) (ell : Fin n → ℝ)
    (lengths : sigma.LengthVec beta ell)
    (faithful : Function.Injective (Lam ell)) (V : Set (OriginalOverlap n))
    (closed : OriginalClosed sigma ell V) (p : Polynomial ℚ) (x : Fin n → ℚ) :
    intervalObservation ell V ((Polynomial.aeval
      (sigma.mat.map (Int.castRingHom ℚ)).transpose.mulVecLin p) x)=
      (Polynomial.aeval (originalGraphTransfer sigma ell V closed) p)
        (intervalObservation ell V x) := by
  let f := (sigma.mat.map (Int.castRingHom ℚ)).transpose.mulVecLin
  let g := originalGraphTransfer sigma ell V closed
  let observe := intervalObservation ell V
  have commute (y : Fin n → ℚ) : observe (f y)=g (observe y) :=
    intervalObservation_intertwines sigma beta beta_nonnegative ell lengths faithful V closed y
  have powers : ∀ k : ℕ, ∀ y, observe ((f^k) y)=(g^k) (observe y) := by
    intro k
    induction k with
    | zero => intro y; rfl
    | succ k ih =>
      intro y
      rw [pow_succ',Module.End.mul_apply,commute,ih,pow_succ',Module.End.mul_apply]
  change observe ((Polynomial.aeval f p) x)=(Polynomial.aeval g p) (observe x)
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add,LinearMap.add_apply]
    rw [hp,hq]
  | monomial k c =>
    simp only [Polynomial.aeval_monomial,Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc,one_mul,LinearMap.smul_apply,map_smul,powers]

/-- The ORIGINAL irreducible polynomial divides the complete indexed
overlap matrix polynomial. This is an auxiliary-graph spectral constraint,
not a second factor of the original incidence polynomial. -/
theorem original_graph_charpoly_divisibility (sigma : Subst n)
    (irreducible : Irreducible (sigma.mat.charpoly.map (Int.castRingHom ℚ)))
    (beta : ℝ) (beta_nonnegative : 0≤beta) (ell : Fin n → ℝ)
    (lengths : sigma.LengthVec beta ell) (V : Set (OriginalOverlap n)) [Fintype V]
    (nonempty : V.Nonempty) (legal : ∀ v∈V, Subst.IsOverlap ell (originalProjection ell v))
    (closed : OriginalClosed sigma ell V) :
    sigma.mat.charpoly.map (Int.castRingHom ℚ) ∣
      (originalGraphMatrix sigma ell V closed).charpoly.map (Int.castRingHom ℚ) := by
  obtain ⟨v,hv⟩ := nonempty
  rw [← minpoly_eq_original_of_irreducible sigma irreducible beta ell lengths v.1]
  exact minpoly_dvd_originalGraph_charpoly sigma beta beta_nonnegative ell lengths V ⟨v,hv⟩
    legal closed

/-- Full native trap consequence: the matrix is the COMPLETE actual
indexed child-count matrix of a derived original-coordinate graph. It is
not an arbitrarily chosen matrix with the desired factor. -/
theorem native_trap_original_spectral_data (sigma : Subst n)
    (irreducible : Irreducible (sigma.mat.charpoly.map (Int.castRingHom ℚ)))
    (beta : ℝ) (beta_nonnegative : 0≤beta) (ell : Fin n → ℝ)
    (lengths : sigma.LengthVec beta ell)
    (T : Finset (Subst.Overlap n)) (seed : Subst.Overlap n) (root : seed∈T)
    (realized : sigma.RealOverlap beta ell seed)
    (legal : ∀ o∈T, Subst.IsOverlap ell o ∧ ¬Subst.coincident o)
    (closed : ∀ o∈T, ∀ c, sigma.IsChild beta ell o c → c∈T) :
    ∃ V : Set (OriginalOverlap n), ∃ finite : V.Finite,
      ∃ closedV : OriginalClosed sigma ell V,
        V.Nonempty ∧ (∃ v∈V, originalProjection ell v=seed) ∧
        (∀ v∈V, originalProjection ell v∈T) ∧
        (∀ v∈V, Subst.IsOverlap ell (originalProjection ell v) ∧
          ¬Subst.coincident (originalProjection ell v)) ∧
        n≤V.ncard ∧ n≤T.card ∧
        (letI : Fintype V := finite.fintype;
          sigma.mat.charpoly.map (Int.castRingHom ℚ) ∣
            (originalGraphMatrix sigma ell V closedV).charpoly.map (Int.castRingHom ℚ)) := by
  have faithful := Lam_injective_of_irreducible sigma irreducible beta ell lengths
  classical
  obtain ⟨V,finite,nonempty,lift,within,_reaches,legalV,closedV⟩ :=
    native_trap_has_finite_original_lift sigma beta ell lengths faithful T seed root realized legal closed
  have lower := original_graph_state_bound sigma irreducible beta beta_nonnegative ell lengths V finite
    nonempty (fun v hv => (legalV v hv).1) closedV
  have image_subset : (originalProjection ell) '' V ⊆ (T : Set (Subst.Overlap n)) := by
    rintro o ⟨v,hv,rfl⟩
    exact within v hv
  have upper : V.ncard≤T.card := by
    calc
      V.ncard = ((originalProjection ell) '' V).ncard :=
        (originalProjection_injective ell faithful).injOn.ncard_image.symm
      _ ≤ (T : Set (Subst.Overlap n)).ncard := Set.ncard_le_ncard image_subset T.finite_toSet
      _ = T.card := by simp
  refine ⟨V,finite,closedV,nonempty,lift,within,legalV,lower,lower.trans upper,?_⟩
  letI : Fintype V := finite.fintype
  exact original_graph_charpoly_divisibility sigma irreducible beta beta_nonnegative ell lengths V
    nonempty (fun v hv => (legalV v hv).1) closedV

end PisotSpec
