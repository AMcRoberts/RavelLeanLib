import Foundations.NumberTheory.AbelianSurfaces.PointCounts.MarkedSection

/-! Evaluate a continued Hecke word on the actual finite history.
At its active place the incoming change of representative acts by replay.
At all other places the continuation contributes only a level element. -/
namespace Foundations.NumberTheory.AbelianSurfaces.ATG
open Scalar Scalar.Betti Scalar.ArithmeticDiagram Scalar.Cusp NumberField
open Classical
noncomputable section

variable {p : ℕ} {bad : Finset (Surface.Place ℚ)} (K : Subgroup FiniteG)

theorem replay_stamp (w : List (Label p bad)) (nd : DistinctPlaces w) (i : Paths K w)
    (u : List (Label p bad)) (v : Good p bad) (active : ∀ a ∈ u, a.1 = v) :
    ∃ r : K, ∀ j : Paths K u,
      stamp K p bad (endAt K w i * endAt K u j) =
      stamp K p bad ((w.map (heckeElement ℚ p bad)).prod *
        endAt K u (replay K (u.map (heckeElement ℚ p bad)) r j)) := by
  let q := (w.map (heckeElement ℚ p bad)).prod
  let steps := u.map (heckeElement ℚ p bad)
  obtain ⟨l,r,h⟩ := separated_place K v w nd i
  refine ⟨r,?_⟩
  intro j
  let j' := replay K steps r j
  funext a
  by_cases hv : a = v
  · subst a
    have eq : coordinates (placeOf v) (endAt K w i * endAt K u j) =
        coordinates (placeOf v) (l.val * (q * endAt K u j') * (remainderAt K steps r j).val) := by
      rw [coordinates_mul,h,← coordinates_mul]
      apply congrArg
      change l.val * q * r.val * endpoint K steps j =
        l.val * (q * endpoint K steps (replay K steps r j)) * _
      rw [mul_assoc, replay_value]
      simp only [mul_assoc]
    rw [stamp_local K v eq,stamp_fixed]
  · have absent : a ∉ u.map Prod.fst := by
      intro mem
      obtain ⟨b,hb,eq⟩ := List.mem_map.mp mem
      exact hv (eq.symm.trans (active b hb))
    have erase (b : FiniteG) (k : Paths K u) :
        stamp K p bad (b * endAt K u k) a = stamp K p bad b a := by
      obtain ⟨g,hg⟩ := (absent_place K a u absent k).2
      have eq : coordinates (placeOf a) (b * endAt K u k) =
          coordinates (placeOf a) (b * g.val) := by rw [coordinates_mul,hg,coordinates_mul]
      rw [stamp_local K a eq,stamp_right K _ _ g.property]
    rw [erase,erase,separated_stamp K w nd i]
    rfl

variable [∀ g, Fintype (Sheets K g)] (compact : IsCompact (K : Set FiniteG))
  (c : Label p bad → ℂ) (o : Ordering p bad)
  (z : FrameOrbit ℚ) (f : sections K) (L : (Stamp p bad →₀ ℂ) →ₗ[ℂ] ℂ)

include compact in
theorem replay_reading (mark : f.val z = jointValue K L)
    (w : List (Label p bad)) (nd : DistinctPlaces w) (i : Paths K w)
    (u : List (Label p bad)) (v : Good p bad) (active : ∀ a ∈ u, a.1 = v) :
    (actWord K u f).val z (endAt K w i) =
    (actWord K u f).val z (w.map (heckeElement ℚ p bad)).prod := by
  obtain ⟨r,eq⟩ := replay_stamp K w nd i u v active
  rw [act_expansion,act_expansion,mark]
  apply Fintype.sum_equiv (replay K (u.map (heckeElement ℚ p bad)) r)
  intro j
  simp only [jointValue,map_mul,history_weight K compact,readStamp,eq j]
  rfl

include compact in
theorem endpoint_reading (mark : f.val z = jointValue K L) (laws : MarkedLaws K c o z f)
    (w : List (Label p bad)) (nd : DistinctPlaces w) (i : Paths K w)
    (u : List (Label p bad)) (v : Good p bad) (active : ∀ a ∈ u, a.1 = v)
    (ord : Follows o (w ++ u)) :
    (actWord K u f).val z (endAt K w i) = (u.map c).prod * f.val z (endAt K w i) := by
  have base := laws.2.2.2.2.2.1 w nd
  have both := follows_action K c o z f laws _ ord
  have split : actWord K (w ++ u) f = actWord K w (actWord K u f) := by
    rw [actWord,List.map_append,List.prod_append,Module.End.mul_apply]
    rfl
  rw [split,act_expansion,List.map_append,List.prod_append,← base,act_expansion] at both
  have same (j : Paths K w) : f.val z (endAt K w j) = f.val z (endAt K w i) := by
    rw [mark,jointValue,jointValue,history_weight K compact,history_weight K compact,
      readStamp,readStamp,separated_stamp K w nd j,separated_stamp K w nd i]
  have next (j : Paths K w) : (actWord K u f).val z (endAt K w j) =
      (actWord K u f).val z (endAt K w i) :=
    (replay_reading K compact z f L mark w nd j u v active).trans
      (replay_reading K compact z f L mark w nd i u v active).symm
  simp only [one_mul,next,same,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_assoc] at both
  have nz : (Fintype.card (Paths K w) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨i⟩).ne'
  rw [mul_comm (u.map c).prod]
  exact mul_left_cancel₀ nz both

/-- The value of the table at a single place, with the identity at all others. -/
def localEntry (s : Stamp p bad) (v : Good p bad) :=
  L (Finsupp.single (Function.update (stamp K p bad 1) v (s v)) 1)

def tensorTable : (Stamp p bad →₀ ℂ) →ₗ[ℂ] ℂ :=
  Finsupp.linearCombination ℂ fun s => ∏ᶠ v, localEntry K L s v

omit [∀ g, Fintype (Sheets K g)] in
theorem tensor_eval (b : FiniteG) :
    readStamp K (tensorTable K L) b = ∏ᶠ v, localEntry K L (stamp K p bad b) v := by
  rw [readStamp,tensorTable,Finsupp.linearCombination_single,one_smul]

omit [∀ g, Fintype (Sheets K g)] in
theorem unused_stamp (v : Good p bad) {b : FiniteG} (h : Unused K v b) :
    stamp K p bad b v = stamp K p bad 1 v := by
  obtain ⟨k,hk⟩ := h
  rw [stamp_local K v hk]
  simpa only [one_mul] using congrFun (stamp_right (p := p) (bad := bad) K 1 k.val k.property) v

omit [∀ g, Fintype (Sheets K g)] in
theorem endpoint_finite (w : List (Label p bad)) (i : Paths K w) :
    FiniteUse K p bad (endAt K w i) := by
  apply (w.map Prod.fst).finite_toSet.subset
  intro v hv
  exact by_contra fun ne => hv (absent_place K v w ne i).2

theorem localEntry_one (pass : Fits K c L o) (v : Good p bad)
    {b : FiniteG} (h : Unused K v b) : localEntry K L (stamp K p bad b) v = 1 := by
  have eq := fits_one K c L o pass
  rw [jointValue,map_one,one_mul,readStamp] at eq
  rw [localEntry,unused_stamp K v h,Function.update_eq_self]
  exact eq

theorem tensor_local (pass : Fits K c L o) (v : Good p bad)
    (u : List (Label p bad)) (active : ∀ a ∈ u, a.1 = v) (j : Paths K u) :
    readStamp K (tensorTable K L) (endAt K u j) = readStamp K L (endAt K u j) := by
  have absent (a : Good p bad) (ne : a ≠ v) : Unused K a (endAt K u j) := by
    apply (absent_place K a u _ j).2
    intro hit
    obtain ⟨b,hb,e⟩ := List.mem_map.mp hit
    exact ne (e.symm.trans (active b hb))
  rw [tensor_eval,finprod_eq_single _ v (fun a ne => localEntry_one K c o L pass a (absent a ne))]
  have e : Function.update (stamp K p bad 1) v (stamp K p bad (endAt K u j) v) =
      stamp K p bad (endAt K u j) := by
    funext a
    by_cases ha : a = v
    · subst a
      rw [Function.update_self]
    rw [Function.update_of_ne ha,unused_stamp K a (absent a ha)]
  rw [localEntry,e,readStamp]

theorem tensor_split (pass : Fits K c L o) (b d : FiniteG) (fb : FiniteUse K p bad b)
    (fd : FiniteUse K p bad d) (sep : ∀ v : Good p bad, Unused K v b ∨ Unused K v d) :
    readStamp K (tensorTable K L) (b*d) =
      readStamp K (tensorTable K L) b * readStamp K (tensorTable K L) d := by
  have finite (a : FiniteG) (h : FiniteUse K p bad a) :
      Function.HasFiniteMulSupport (localEntry K L (stamp K p bad a)) :=
    Set.Finite.subset h (fun v ne hv => ne (localEntry_one K c o L pass v hv))
  rw [tensor_eval,tensor_eval,tensor_eval,← finprod_mul_distrib (finite b fb) (finite d fd)]
  apply congrArg finprod
  funext v
  rcases sep v with hb|hd
  · rw [localEntry_one K c o L pass v hb,one_mul]
    obtain ⟨k,hk⟩ := hb
    have e : coordinates (placeOf v) (b*d) = coordinates (placeOf v) (k.val*d* (1 : K).val) := by
      rw [Subgroup.coe_one,mul_one,coordinates_mul,hk,coordinates_mul]
    rw [localEntry,localEntry,stamp_local K v e,stamp_fixed]
  · rw [localEntry_one K c o L pass v hd,mul_one]
    obtain ⟨k,hk⟩ := hd
    have e : coordinates (placeOf v) (b*d) = coordinates (placeOf v) (b*k.val) := by
      rw [coordinates_mul,hk,coordinates_mul]
    rw [localEntry,localEntry,stamp_local K v e,stamp_right K _ _ k.property]

theorem tensor_append (pass : Fits K c L o) (w u : List (Label p bad))
    (sep : ∀ v, v ∉ w.map Prod.fst ∨ v ∉ u.map Prod.fst) :
    tensorTable K L (mixedRow K (w ++ u)) =
      tensorTable K L (mixedRow K w) * tensorTable K L (mixedRow K u) := by
  rw [read_mixed,read_mixed,read_mixed,Finset.sum_mul]
  simp only [Finset.mul_sum]
  let total (a : List FiniteG) :=
    ∑ i : History K a, readStamp K (tensorTable K L) (endpoint K a i)
  change total ((w ++ u).map (heckeElement ℚ p bad)) = _
  rw [List.map_append,← Fintype.sum_prod_type']
  unfold total
  apply Fintype.sum_equiv (cutEquiv K (w.map (heckeElement ℚ p bad)) (u.map (heckeElement ℚ p bad)))
  intro i
  rw [cut_endpoint]
  apply tensor_split K c o L pass _ _ (endpoint_finite K w _) (endpoint_finite K u _)
  intro v
  exact (sep v).imp (fun h => (absent_place K v w h _).2) (fun h => (absent_place K v u h _).2)

theorem tensor_row (pass : Fits K c L o) (w : List (Label p bad)) (hw : Ordinary w) :
    ∃ u : List (Label p bad), u.Perm w ∧
      tensorTable K L (mixedRow K u) = coefficient c u := by
  induction w using WellFounded.induction (measure List.length).wf with
  | h w ih =>
    cases w with
    | nil =>
      refine ⟨[],List.Perm.refl _,?_⟩
      have val := fits_one K c L o pass
      rw [jointValue,map_one,one_mul] at val
      rw [read_mixed]
      change (∑ _ : Unit, readStamp K (tensorTable K L) 1) = 1 / scale ℚ 1
      rw [Fintype.sum_unique,tensor_eval,map_one,div_one]
      exact finprod_eq_one_of_forall_eq_one (fun v => localEntry_one K c o L pass v (unused_one K v))
    | cons a w =>
      let pred := fun i : Label p bad => decide (a.1 = i.1)
      let left := a :: w.filter pred
      let right := w.filter (fun i => !pred i)
      have split : (left ++ right).Perm (a :: w) :=
        List.Perm.cons a (List.filter_append_perm pred w)
      have lhs : Ordinary left := fun i hi =>
        hw i (split.mem_iff.mp (List.mem_append_left _ hi))
      have rhs : Ordinary right := fun i hi =>
        hw i (split.mem_iff.mp (List.mem_append_right _ hi))
      have shorter : right.length < (a :: w).length :=
        Nat.lt_succ_of_le (List.length_filter_le _ _)
      obtain ⟨u,pu,eu⟩ := ih right shorter rhs
      obtain ⟨s,ps⟩ := order_row o left lhs
      have active (b) (hb : b ∈ o.word s) : b.1 = a.1 := by
        rcases List.mem_cons.mp (ps.mem_iff.mp hb) with e|m
        · rw [e]
        exact (of_decide_eq_true (List.mem_filter.mp m).2).symm
      have miss : a.1 ∉ u.map Prod.fst := by
        intro h
        obtain ⟨b,hb,e⟩ := List.mem_map.mp h
        have avoid := (List.mem_filter.mp (pu.mem_iff.mp hb)).2
        simp [pred,e] at avoid
      have sep (v : Good p bad) : v ∉ (o.word s).map Prod.fst ∨ v ∉ u.map Prod.fst := by
        by_cases hv : v = a.1
        · exact Or.inr (hv.symm ▸ miss)
        left
        intro h
        obtain ⟨b,hb,e⟩ := List.mem_map.mp h
        exact hv (e.symm.trans (active b hb))
      have localEq : tensorTable K L (mixedRow K (o.word s)) = coefficient c (o.word s) := by
        rw [← pass s,read_mixed,read_mixed]
        exact Finset.sum_congr rfl (fun j _ => tensor_local K c o L pass a.1 _ active j)
      refine ⟨o.word s ++ u,(ps.append pu).trans split,?_⟩
      rw [tensor_append K c o L pass _ _ sep,localEq,eu]
      simp only [coefficient,weight,List.map_append,List.prod_append,map_mul,div_mul_div_comm]

theorem tensor_ordering (pass : Fits K c L o) :
    ∃ order : Ordering p bad, Fits K c (tensorTable K L) order := by
  choose words perms eq using fun s : Sector p bad => tensor_row K c o L pass _ (o.ordinary s)
  have ordinary (s) : Ordinary (words s) := fun i hi => o.ordinary s i ((perms s).mem_iff.mp hi)
  have degreeEq (s) : shape (words s) = s.val := by
    rw [← o.degree_eq s]
    funext v
    rw [degree_counts,degree_counts,(perms s).count_eq,(perms s).count_eq]
  exact ⟨⟨words,ordinary,degreeEq⟩,eq⟩

/-- An entire block, including all repeated cuts within the block, acts
on the given incoming finite argument. No restriction is put on the
multiplicities of the other primes in that argument. -/
theorem tensor_action (pass : Fits K c L o)
    (mark : f.val z = jointValue K (tensorTable K L))
    (b : FiniteG) (fin : FiniteUse K p bad b) (u : List (Label p bad))
    (fresh : ∀ v ∈ u.map Prod.fst, Unused K v b) :
    (actWord K u f).val z b = (actWord K u f).val z 1 * f.val z b := by
  rw [act_expansion,act_expansion,mark,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  have sep (v : Good p bad) : Unused K v b ∨ Unused K v (endAt K u i) := by
    by_cases hit : v ∈ u.map Prod.fst
    · exact Or.inl (fresh v hit)
    exact Or.inr (absent_place K v u hit i).2
  rw [one_mul,jointValue,jointValue,jointValue,map_mul,
    tensor_split K c o L pass b _ fin (endpoint_finite K u i) sep,
    mul_mul_mul_comm,mul_comm (scale ℚ b * _)]

/-- Every single-place power, evaluated at the indexed endpoint itself. -/
theorem tensor_power (pass : Fits K c L o)
    (mark : f.val z = jointValue K (tensorTable K L))
    (order : Ordering p bad) (laws : MarkedLaws K c order z f)
    (w : List (Label p bad)) (i : Paths K w) (v : Good p bad)
    (unused : Unused K v (endAt K w i)) (j : Fin 3) (n : ℕ) :
    ((sectionHecke K (heckeElement ℚ p bad (v,j)) ^ n) f).val z (endAt K w i) =
      c (v,j) ^ n * f.val z (endAt K w i) := by
  have fresh (a) (ha : a ∈ (List.replicate n (v,j)).map Prod.fst) :
      Unused K a (endAt K w i) := by
    rw [List.map_replicate] at ha
    rw [(List.mem_replicate.mp ha).2]
    exact unused
  have eq := tensor_action K c o z f L pass mark _ (endpoint_finite K w i) _ fresh
  rw [act_power,laws.2.2.2.2.1] at eq
  exact eq

def offPrime (v : Good p bad) (w : List (Label p bad)) :=
  w.filter (fun a => decide (v ≠ a.1))

theorem grouped_cuts (v : Good p bad) (w : List (Label p bad)) :
    SameCuts w (offPrime v w ++ atPrime v w) := by
  intro r
  induction w with
  | nil => rfl
  | cons a w ih =>
    by_cases hv : v = a.1
    · by_cases hr : r = a.1
      · subst r
        subst v
        have empty : atPrime a.1 (offPrime a.1 w) = [] := by
          rw [atPrime,List.filter_eq_nil_iff]
          intro b hb
          exact fun hit => of_decide_eq_true (List.mem_filter.mp hb).2 (of_decide_eq_true hit)
        simp only [atPrime,List.filter_append] at empty ih
        simp only [offPrime,atPrime,List.filter_cons,List.filter_append,decide_true,
          ne_eq,not_true_eq_false,decide_false,Bool.false_eq_true,ite_false,ite_true] at ih ⊢
        rw [show (w.filter (fun b => decide (a.1 ≠ b.1))).filter
          (fun b => decide (a.1 = b.1)) = [] from empty,List.nil_append] at ih ⊢
        exact congrArg (List.cons a) ih
      simpa [offPrime,atPrime,hv,hr,List.filter_append] using ih
    · by_cases hr : r = a.1
      · simp [offPrime,atPrime,hv,hr,List.filter_append] at ih ⊢
        exact ih
      simpa [offPrime,atPrime,hv,hr,List.filter_append] using ih

omit [∀ g, Fintype (Sheets K g)] in
theorem grouped_paths (v : Good p bad) (w : List (Label p bad)) :
    ∃ E : Paths K w ≃ Paths K (offPrime v w) × Paths K (atPrime v w),
      ∀ i, ∃ k : K, endAt K w i =
        endAt K (offPrime v w) (E i).1 * endAt K (atPrime v w) (E i).2 * k.val := by
  have h := recut K _ _ (grouped_cuts v w)
  rw [List.map_append] at h
  obtain ⟨e,he⟩ := h
  refine ⟨e.trans (cutEquiv K _ _),fun i => ?_⟩
  obtain ⟨k,hk⟩ := he i
  rw [cut_endpoint] at hk
  exact ⟨k,hk⟩

/-- All previously used places, including arbitrarily deep mixed words
at the active place. The same permutation works for every continuation. -/
theorem grouped_action (pass : Fits K c L o)
    (mark : f.val z = jointValue K (tensorTable K L))
    (v : Good p bad) (w : List (Label p bad)) :
    ∃ E : Paths K w ≃ Paths K (offPrime v w) × Paths K (atPrime v w),
      ∀ i, ∀ u : List (Label p bad), (∀ a ∈ u, a.1 = v) →
        (actWord K u f).val z (endAt K w i) =
          f.val z (endAt K (offPrime v w) (E i).1) *
            (actWord K u f).val z (endAt K (atPrime v w) (E i).2) := by
  obtain ⟨E,hE⟩ := grouped_paths K v w
  refine ⟨E,fun i u active => ?_⟩
  obtain ⟨k,hk⟩ := hE i
  rw [hk,(actWord K u f).property.2.1 _ _ _ k.property,act_expansion,act_expansion,
    mark,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  let d := endAt K (atPrime v w) (E i).2
  let b := endAt K (offPrime v w) (E i).1
  have outside (r : Good p bad) (e : r ≠ v) : Unused K r (d * endAt K u j) := by
    have absent : r ∉ (atPrime v w).map Prod.fst := by
      intro hit
      obtain ⟨a,ha,eq⟩ := List.mem_map.mp hit
      exact e (eq.symm.trans (of_decide_eq_true (List.mem_filter.mp ha).2).symm)
    have miss : r ∉ u.map Prod.fst := by
      intro hit
      obtain ⟨a,ha,eq⟩ := List.mem_map.mp hit
      exact e (eq.symm.trans (active a ha))
    obtain ⟨k₁,h₁⟩ := (absent_place K r _ absent (E i).2).2
    obtain ⟨k₂,h₂⟩ := (absent_place K r _ miss j).2
    exact ⟨k₁*k₂,by rw [coordinates_mul,Subgroup.coe_mul,coordinates_mul,h₂]; rw [show coordinates (placeOf r) d = _ from h₁]⟩
  have sep (r : Good p bad) : Unused K r b ∨ Unused K r (d * endAt K u j) := by
    by_cases e : r = v
    · subst r
      left
      apply (absent_place K v (offPrime v w) _ (E i).1).2
      intro hit
      obtain ⟨a,ha,eq⟩ := List.mem_map.mp hit
      exact (of_decide_eq_true (List.mem_filter.mp ha).2) eq.symm
    exact Or.inr (outside r e)
  have fin : FiniteUse K p bad (d * endAt K u j) := by
    apply (Set.finite_singleton v).subset
    exact fun r hr => by_contra fun ne => hr (outside r ne)
  rw [mul_assoc,jointValue,jointValue,jointValue,map_mul,
    tensor_split K c o L pass b _ (endpoint_finite K _ (E i).1) fin sep,mul_mul_mul_comm]

include compact in
theorem return_reading (pass : Fits K c L o)
    (mark : f.val z = jointValue K (tensorTable K L))
    (order : Ordering p bad) (laws : MarkedLaws K c order z f)
    (w : List (Label p bad)) (i : Paths K w) (v : Good p bad)
    (nd : DistinctPlaces (atPrime v w)) (u : List (Label p bad)) (active : ∀ a ∈ u, a.1 = v)
    (ord : Follows order (atPrime v w ++ u)) :
    (actWord K u f).val z (endAt K w i) = (u.map c).prod * f.val z (endAt K w i) := by
  obtain ⟨E,eq⟩ := grouped_action K c o z f L pass mark v w
  have base := eq i [] (by simp)
  change f.val z (endAt K w i) =
    f.val z (endAt K (offPrime v w) (E i).1) * f.val z (endAt K (atPrime v w) (E i).2) at base
  rw [eq i u active,endpoint_reading K compact c order z f _ mark laws _ nd _ u v active ord,base]
  exact mul_left_comm _ _ _

#print axioms replay_stamp
#print axioms endpoint_reading
#print axioms tensor_ordering
#print axioms tensor_action
#print axioms tensor_power
#print axioms grouped_action
#print axioms return_reading
end
end Foundations.NumberTheory.AbelianSurfaces.ATG
