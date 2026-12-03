import Foundations.Substitutions.Dynamics.NativeIntervalGraph

/-! NC makes exchange free. Its even interval carrier and an odd linear
observation then require separate auxiliary dimensions. The odd observation
is NOT presumed to intertwine; its exact defect is kept. -/
namespace PisotSpec

variable {n : ℕ}

def originalExchange (v : OriginalOverlap n) : OriginalOverlap n := (v.2.1,v.1,-v.2.2)

theorem originalExchange_involutive : Function.Involutive (originalExchange (n := n)) := by
  intro v
  cases v with
  | mk a rest => cases rest; simp [originalExchange]

theorem originalExchange_overlap (ell : Fin n → ℝ) (v : OriginalOverlap n) :
    Subst.IsOverlap ell (originalProjection ell (originalExchange v)) ↔
      Subst.IsOverlap ell (originalProjection ell v) := by
  have neg : Lam ell (-v.2.2) = -Lam ell v.2.2 := by simp [Lam]
  change (Lam ell (-v.2.2) < ell v.2.1 ∧ -ell v.1 < Lam ell (-v.2.2)) ↔
    (Lam ell v.2.2 < ell v.1 ∧ -ell v.2.1 < Lam ell v.2.2)
  rw [neg]
  constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]

theorem originalExchange_coincident (ell : Fin n → ℝ) (v : OriginalOverlap n) :
    Subst.coincident (originalProjection ell (originalExchange v)) ↔
      Subst.coincident (originalProjection ell v) := by
  change (v.2.1=v.1 ∧ Lam ell (-v.2.2)=0) ↔ (v.1=v.2.1 ∧ Lam ell v.2.2=0)
  have neg : Lam ell (-v.2.2) = -Lam ell v.2.2 := by simp [Lam]
  rw [neg,neg_eq_zero]
  exact and_congr eq_comm Iff.rfl

theorem originalExchange_free (ell : Fin n → ℝ) (v : OriginalOverlap n)
    (NC : ¬Subst.coincident (originalProjection ell v)) : originalExchange v≠v := by
  intro fixed
  have labels := congrArg (fun t : OriginalOverlap n => t.1) fixed
  have counts := congrArg (fun t : OriginalOverlap n => t.2.2) fixed
  have zero : v.2.2=0 := by
    funext a
    have h := congrFun counts a
    change -v.2.2 a=v.2.2 a at h
    change v.2.2 a=0
    linarith
  apply NC
  exact ⟨labels.symm,by simp [zero,Lam,originalProjection]⟩

theorem originalExchange_child (sigma : Subst n) (v : OriginalOverlap n) (j k : ℕ)
    (hj : j<(sigma.img v.1).length) (hk : k<(sigma.img v.2.1).length) :
    originalChild sigma (originalExchange v) k j hk hj=
      originalExchange (originalChild sigma v j k hj hk) := by
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · rfl
    · change (sigma.mat.map (Int.castRingHom ℚ)).mulVec (-v.2.2)+
        wordCounts ((sigma.img v.1).take j)+(-1 : ℚ) • wordCounts ((sigma.img v.2.1).take k)=_
      rw [Matrix.mulVec_neg]
      simp only [originalExchange,originalChild,neg_one_smul]
      abel

def exchangeClosure (V : Set (OriginalOverlap n)) : Set (OriginalOverlap n) :=
  V ∪ originalExchange '' V

theorem exchangeClosure_exchange (V : Set (OriginalOverlap n))
    {v : OriginalOverlap n} (member : v∈exchangeClosure V) :
    originalExchange v∈exchangeClosure V := by
  rcases member with h | ⟨w,hw,rfl⟩
  · exact Or.inr ⟨v,h,rfl⟩
  · left
    rw [originalExchange_involutive w]
    exact hw

theorem exchangeClosure_closed (sigma : Subst n) (ell : Fin n → ℝ)
    (V : Set (OriginalOverlap n)) (closed : OriginalClosed sigma ell V) :
    OriginalClosed sigma ell (exchangeClosure V) := by
  intro v hv j k hj hk overlap
  rcases hv with hv | ⟨w,hw,rfl⟩
  · exact Or.inl (closed v hv j k hj hk overlap)
  · have exchanged := originalExchange_child sigma w k j hk hj
    rw [exchanged]
    apply Or.inr
    refine ⟨originalChild sigma w k j hk hj,closed w hw k j hk hj ?_,rfl⟩
    apply (originalExchange_overlap ell _).mp
    rwa [← exchanged]

section Carrier

variable (V : Set (OriginalOverlap n))
    (exclosed : ∀ v∈V, originalExchange v∈V)

def fibreExchange (v : V) : V := ⟨originalExchange v.val,exclosed v.val v.property⟩

theorem fibreExchange_involutive : Function.Involutive (fibreExchange V exclosed) := by
  intro v
  apply Subtype.ext
  exact originalExchange_involutive v.val

theorem intervalObservation_even (sigma : Subst n)
    (irreducible : Irreducible (sigma.mat.charpoly.map (Int.castRingHom ℚ)))
    (beta : ℝ) (ell : Fin n → ℝ) (lengths : sigma.LengthVec beta ell)
    (x : Fin n → ℚ) (v : V) :
    intervalObservation ell V x (fibreExchange V exclosed v)=intervalObservation ell V x v := by
  change dotProduct (originalIntervalCharge ell (originalExchange v.val)) x=_
  simpa [originalExchange,intervalObservation] using congrArg (fun C => dotProduct C x)
    (originalIntervalCharge_exchange sigma irreducible beta ell lengths v.val)

noncomputable def sheetSign [Fintype V] (v : V) : ℚ :=
  if (Fintype.equivFin V v).val < (Fintype.equivFin V (fibreExchange V exclosed v)).val then 1 else -1

theorem sheetSign_ne_zero [Fintype V] (v : V) : sheetSign V exclosed v≠0 := by
  unfold sheetSign
  split_ifs <;> norm_num

theorem sheetSign_exchange [Fintype V] {ell : Fin n → ℝ}
    (NC : ∀ v∈V, ¬Subst.coincident (originalProjection ell v)) (v : V) :
    sheetSign V exclosed (fibreExchange V exclosed v) = -sheetSign V exclosed v := by
  have different : fibreExchange V exclosed v≠v := by
    intro h
    exact originalExchange_free ell v.val (NC v.val v.property) (congrArg Subtype.val h)
  have codes : (Fintype.equivFin V v).val≠
      (Fintype.equivFin V (fibreExchange V exclosed v)).val := by
    intro same
    exact different ((Fintype.equivFin V).injective (Fin.ext same)).symm
  unfold sheetSign
  rw [fibreExchange_involutive V exclosed]
  split_ifs <;> norm_num at * <;> omega

noncomputable def evenOddObservation (ell : Fin n → ℝ) [Fintype V] :
    ((Fin n → ℚ) × (Fin n → ℚ)) →ₗ[ℚ] (V → ℚ) where
  toFun p v := intervalObservation ell V p.1 v+sheetSign V exclosed v*intervalObservation ell V p.2 v
  map_add' p q := by
    funext v
    simp only [Prod.fst_add,Prod.snd_add,map_add,Pi.add_apply,mul_add]
    ring
  map_smul' c p := by
    funext v
    change intervalObservation ell V (c • p.1) v+
      sheetSign V exclosed v*intervalObservation ell V (c • p.2) v=
      c*(intervalObservation ell V p.1 v+sheetSign V exclosed v*intervalObservation ell V p.2 v)
    simp only [map_smul,Pi.smul_apply,smul_eq_mul]
    ring

theorem evenOddObservation_injective (sigma : Subst n)
    (irreducible : Irreducible (sigma.mat.charpoly.map (Int.castRingHom ℚ)))
    (beta : ℝ) (beta_nonnegative : 0≤beta) (ell : Fin n → ℝ)
    (lengths : sigma.LengthVec beta ell) [Fintype V] (nonempty : V.Nonempty)
    (legal : ∀ v∈V, Subst.IsOverlap ell (originalProjection ell v))
    (NC : ∀ v∈V, ¬Subst.coincident (originalProjection ell v))
    (closed : OriginalClosed sigma ell V) :
    Function.Injective (evenOddObservation V exclosed ell) := by
  have Jin := intervalObservation_injective sigma irreducible beta beta_nonnegative ell lengths V nonempty legal closed
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm
  · intro p hp
    change p=0
    have zero : evenOddObservation V exclosed ell p=0 := hp
    have components (v : V) : intervalObservation ell V p.1 v=0 ∧ intervalObservation ell V p.2 v=0 := by
      have h := congrFun zero v
      have h' := congrFun zero (fibreExchange V exclosed v)
      change intervalObservation ell V p.1 v+sheetSign V exclosed v*intervalObservation ell V p.2 v=0 at h
      change intervalObservation ell V p.1 (fibreExchange V exclosed v)+
        sheetSign V exclosed (fibreExchange V exclosed v)*intervalObservation ell V p.2 (fibreExchange V exclosed v)=0 at h'
      rw [intervalObservation_even V exclosed sigma irreducible beta ell lengths,
        intervalObservation_even V exclosed sigma irreducible beta ell lengths,
        sheetSign_exchange V exclosed NC] at h'
      have first : intervalObservation ell V p.1 v=0 := by linarith
      have second : intervalObservation ell V p.2 v=0 := by
        have product : sheetSign V exclosed v*intervalObservation ell V p.2 v=0 := by linarith
        exact (mul_eq_zero.mp product).resolve_left (sheetSign_ne_zero V exclosed v)
      exact ⟨first,second⟩
    apply Prod.ext
    · change p.1=0
      apply Jin
      funext v
      simpa only [map_zero,Pi.zero_apply] using (components v).1
    · change p.2=0
      apply Jin
      funext v
      simpa only [map_zero,Pi.zero_apply] using (components v).2
  · exact bot_le

include exclosed in
theorem exchange_closed_NC_state_bound (sigma : Subst n)
    (irreducible : Irreducible (sigma.mat.charpoly.map (Int.castRingHom ℚ)))
    (beta : ℝ) (beta_nonnegative : 0≤beta) (ell : Fin n → ℝ)
    (lengths : sigma.LengthVec beta ell) (finite : V.Finite) (nonempty : V.Nonempty)
    (legal : ∀ v∈V, Subst.IsOverlap ell (originalProjection ell v))
    (NC : ∀ v∈V, ¬Subst.coincident (originalProjection ell v))
    (closed : OriginalClosed sigma ell V) : 2*n≤V.ncard := by
  let : Fintype V := finite.fintype
  have bound := LinearMap.finrank_le_finrank_of_injective
    (evenOddObservation_injective V exclosed sigma irreducible beta beta_nonnegative ell lengths nonempty legal NC closed)
  simpa [Module.finrank_prod,Module.finrank_pi,Module.finrank_self,← Nat.card_eq_fintype_card,
    Nat.card_coe_set_eq,Nat.card_fin,two_mul] using bound

end Carrier

noncomputable def orientedObservation (ell : Fin n → ℝ) (V : Set (OriginalOverlap n))
    (h : V → ℚ) : (Fin n → ℚ) →ₗ[ℚ] (V → ℚ) where
  toFun x v := h v*intervalObservation ell V x v
  map_add' x y := by funext v; simp [mul_add]
  map_smul' c x := by
    funext v
    change h v*intervalObservation ell V (c • x) v=c*(h v*intervalObservation ell V x v)
    simp only [map_smul,Pi.smul_apply,smul_eq_mul]
    ring

noncomputable def orientationDefect (sigma : Subst n) (ell : Fin n → ℝ)
    (V : Set (OriginalOverlap n)) (closed : OriginalClosed sigma ell V)
    (h : V → ℚ) (v : V) : Fin n → ℚ :=
  ((originalChildren sigma ell V closed v).map
    (fun t => (h t-h v) • originalIntervalCharge ell t.val)).sum

theorem canonical_orientedObservation_odd (sigma : Subst n)
    (irreducible : Irreducible (sigma.mat.charpoly.map (Int.castRingHom ℚ)))
    (beta : ℝ) (ell : Fin n → ℝ) (lengths : sigma.LengthVec beta ell)
    (V : Set (OriginalOverlap n)) [Fintype V]
    (exclosed : ∀ v∈V, originalExchange v∈V)
    (NC : ∀ v∈V, ¬Subst.coincident (originalProjection ell v))
    (x : Fin n → ℚ) (v : V) :
    orientedObservation ell V (sheetSign V exclosed) x (fibreExchange V exclosed v)=
      -orientedObservation ell V (sheetSign V exclosed) x v := by
  change sheetSign V exclosed (fibreExchange V exclosed v)*
      intervalObservation ell V x (fibreExchange V exclosed v)=_
  rw [sheetSign_exchange V exclosed NC,
    intervalObservation_even V exclosed sigma irreducible beta ell lengths]
  change -sheetSign V exclosed v*intervalObservation ell V x v=
    -(sheetSign V exclosed v*intervalObservation ell V x v)
  ring

/-- Exact physical observation of the full original-vector defect. This
is a signed flux, not a presumed nonnegative decreasing potential. -/
theorem orientationDefect_physical_flux (sigma : Subst n) (beta : ℝ)
    (ell : Fin n → ℝ) (V : Set (OriginalOverlap n))
    (closed : OriginalClosed sigma ell V) (h : V → ℚ) (v : V) :
    Lam ell (orientationDefect sigma ell V closed h v)=
      ((originalChildren sigma ell V closed v).map (fun t =>
        ((h t-h v : ℚ) : ℝ)*PairedOccurrenceEnumeration.stateMass (nativeGeometry sigma beta ell)
          (nativePairState ell t.val))).sum := by
  unfold orientationDefect
  rw [Lam_list_sum,List.map_map]
  simp only [Function.comp_def,Lam_smul,Lam_originalIntervalCharge sigma beta]

/-- The candidate odd observation is not silently assumed covariant.
Every indexed child contributes its actual sign-change prefix-cell vector. -/
theorem orientedObservation_defect (sigma : Subst n)
    (irreducible : Irreducible (sigma.mat.charpoly.map (Int.castRingHom ℚ)))
    (beta : ℝ) (beta_nonnegative : 0≤beta) (ell : Fin n → ℝ)
    (lengths : sigma.LengthVec beta ell) (V : Set (OriginalOverlap n))
    (closed : OriginalClosed sigma ell V) (h : V → ℚ) (x : Fin n → ℚ) (v : V) :
    originalGraphTransfer sigma ell V closed (orientedObservation ell V h x) v-
      orientedObservation ell V h ((sigma.mat.map (Int.castRingHom ℚ)).transpose.mulVec x) v=
        dotProduct (orientationDefect sigma ell V closed h v) x := by
  have parent := congrFun
    (intervalObservation_intertwines sigma irreducible beta beta_nonnegative ell lengths V closed x) v
  change intervalObservation ell V ((sigma.mat.map (Int.castRingHom ℚ)).transpose.mulVec x) v=
    ((originalChildren sigma ell V closed v).map (fun t => intervalObservation ell V x t)).sum at parent
  change ((originalChildren sigma ell V closed v).map
    (fun t => h t*intervalObservation ell V x t)).sum-
      h v*intervalObservation ell V ((sigma.mat.map (Int.castRingHom ℚ)).transpose.mulVec x) v=_
  rw [parent]
  have sum (xs : List V) :
      (xs.map (fun t => h t*intervalObservation ell V x t)).sum-
        h v*(xs.map (fun t => intervalObservation ell V x t)).sum=
      dotProduct ((xs.map (fun t => (h t-h v) • originalIntervalCharge ell t.val)).sum) x := by
    induction xs with
    | nil => simp
    | cons t xs ih =>
      simp only [List.map_cons,List.sum_cons,add_dotProduct,smul_dotProduct,smul_eq_mul]
      rw [← ih]
      change _=(h t-h v)*intervalObservation ell V x t+_
      ring
  exact sum _

theorem orientedObservation_intertwines_iff (sigma : Subst n)
    (irreducible : Irreducible (sigma.mat.charpoly.map (Int.castRingHom ℚ)))
    (beta : ℝ) (beta_nonnegative : 0≤beta) (ell : Fin n → ℝ)
    (lengths : sigma.LengthVec beta ell) (V : Set (OriginalOverlap n))
    (closed : OriginalClosed sigma ell V) (h : V → ℚ) :
    (∀ x, orientedObservation ell V h ((sigma.mat.map (Int.castRingHom ℚ)).transpose.mulVec x)=
      originalGraphTransfer sigma ell V closed (orientedObservation ell V h x)) ↔
      ∀ v, orientationDefect sigma ell V closed h v=0 := by
  constructor
  · intro intertwines v
    funext a
    have identity := orientedObservation_defect sigma irreducible beta beta_nonnegative ell lengths V closed h
      (Pi.single a 1) v
    rw [← congrFun (intertwines (Pi.single a 1)) v,sub_self] at identity
    simpa [dotProduct,Pi.single_apply] using identity.symm
  · intro defects x
    funext v
    have identity := orientedObservation_defect sigma irreducible beta beta_nonnegative ell lengths V closed h x v
    rw [defects v,zero_dotProduct] at identity
    exact (sub_eq_zero.mp identity).symm

/-- Every actual native trap admits the symmetric complete lift used by
the NC-specific bound. This doubles an AUXILIARY graph, not the original
alphabet or the number of original incidence factors. -/
theorem native_trap_has_exchange_budget (sigma : Subst n)
    (irreducible : Irreducible (sigma.mat.charpoly.map (Int.castRingHom ℚ)))
    (beta : ℝ) (beta_nonnegative : 0≤beta) (ell : Fin n → ℝ)
    (lengths : sigma.LengthVec beta ell)
    (T : Finset (Subst.Overlap n)) (seed : Subst.Overlap n) (root : seed∈T)
    (realized : sigma.RealOverlap beta ell seed)
    (legal : ∀ o∈T, Subst.IsOverlap ell o ∧ ¬Subst.coincident o)
    (closed : ∀ o∈T, ∀ c, sigma.IsChild beta ell o c → c∈T) :
    ∃ W : Set (OriginalOverlap n), W.Finite ∧ W.Nonempty ∧
      (∃ v∈W, originalProjection ell v=seed) ∧
      (∀ v∈W, Subst.IsOverlap ell (originalProjection ell v) ∧
        ¬Subst.coincident (originalProjection ell v)) ∧
      OriginalClosed sigma ell W ∧ (∀ v∈W, originalExchange v∈W) ∧ 2*n≤W.ncard := by
  obtain ⟨V,finite,nonempty,lift,within,_reaches,legalV,closedV⟩ :=
    native_trap_has_finite_original_lift sigma irreducible beta ell lengths T seed root realized legal closed
  let W := exchangeClosure V
  have finiteW : W.Finite := finite.union (finite.image originalExchange)
  have nonemptyW : W.Nonempty := by
    obtain ⟨v,hv⟩ := nonempty
    exact ⟨v,Or.inl hv⟩
  have legalW : ∀ v∈W, Subst.IsOverlap ell (originalProjection ell v) ∧
      ¬Subst.coincident (originalProjection ell v) := by
    intro v hv
    rcases hv with hv | ⟨w,hw,rfl⟩
    · exact legalV v hv
    · exact ⟨(originalExchange_overlap ell w).mpr (legalV w hw).1,
        fun coin => (legalV w hw).2 ((originalExchange_coincident ell w).mp coin)⟩
  have closedW := exchangeClosure_closed sigma ell V closedV
  have exclosedW : ∀ v∈W, originalExchange v∈W := fun _ hv => exchangeClosure_exchange V hv
  refine ⟨W,finiteW,nonemptyW,?_,legalW,closedW,exclosedW,?_⟩
  · obtain ⟨v,hv,project⟩ := lift
    exact ⟨v,Or.inl hv,project⟩
  · exact exchange_closed_NC_state_bound W exclosedW sigma irreducible beta beta_nonnegative ell lengths finiteW
      nonemptyW (fun v hv => (legalW v hv).1) (fun v hv => (legalW v hv).2) closedW

end PisotSpec
