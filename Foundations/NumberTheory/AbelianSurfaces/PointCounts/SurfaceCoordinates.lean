import Foundations.NumberTheory.AbelianSurfaces.PointCounts.SurfaceTransport

/-! One level element simultaneously agrees with an arbitrary incoming
argument outside finitely many places. Use the exact cylinder of the
identity in the open level, with both inverses and multipliers retained. -/
namespace Foundations.NumberTheory.AbelianSurfaces.ATG
open Scalar Scalar.Betti Scalar.ArithmeticDiagram NumberField Matrix
open Classical IsDedekindDomain HeightOneSpectrum
open scoped NumberField.AdeleRing RestrictedProduct Topology
noncomputable section

private def mask (s : Prime → Bool) : 𝔸ᶠ[ℚ] :=
  RestrictedProduct.structureMap (fun w : Prime => w.adicCompletion ℚ)
    (fun w => (w.adicCompletionIntegers ℚ : Set (At w))) Filter.cofinite
    (fun w => if s w then 1 else 0)

private theorem mask_cont : Continuous mask := by
  apply RestrictedProduct.isEmbedding_structureMap.continuous.comp
  apply continuous_pi
  intro w
  exact (continuous_of_discreteTopology (f := fun t : Bool =>
    if t then (1 : w.adicCompletionIntegers ℚ) else 0)).comp (continuous_apply w)

private theorem mask_at (s : Prime → Bool) (w : Prime) :
    evAt w (mask s) = if s w then 1 else 0 := by
  change Subtype.val (if s w then (1 : w.adicCompletionIntegers ℚ) else 0) = _
  split <;> rfl

private def block (s : Prime → Bool) (a : Four 𝔸ᶠ[ℚ]) :=
  mask s • a + (1 - mask s) • (1 : Four 𝔸ᶠ[ℚ])

private def factor (s : Prime → Bool) (a : 𝔸ᶠ[ℚ]) :=
  mask s * a + (1 - mask s)

private theorem block_at (s : Prime → Bool) (w : Prime) (a : Four 𝔸ᶠ[ℚ]) :
    (block s a).map (evAt w) = if s w then a.map (evAt w) else 1 := by
  ext i j
  by_cases h : s w = true
  · simp [block,mask_at,h]
  · by_cases e : i = j <;> simp [block,mask_at,h,Matrix.one_apply,e]

private theorem factor_at (s : Prime → Bool) (w : Prime) (a : 𝔸ᶠ[ℚ]) :
    evAt w (factor s a) = if s w then evAt w a else 1 := by
  by_cases h : s w = true <;> simp [factor,mask_at,h]

private theorem ext_four {a b : Four 𝔸ᶠ[ℚ]}
    (eq : ∀ w, a.map (evAt w) = b.map (evAt w)) : a = b := by
  ext i j : 1
  apply Subtype.ext
  funext w
  exact congrFun (congrFun (eq w) i) j

private theorem block_inverse (s : Prime → Bool) {a b : Four 𝔸ᶠ[ℚ]} (eq : a*b = 1) :
    block s a * block s b = 1 := by
  apply ext_four
  intro w
  rw [Matrix.map_mul,block_at,block_at]
  split
  · rw [← Matrix.map_mul,eq]
  rw [one_mul,Matrix.map_one _ (map_zero _) (map_one _)]

private theorem factor_inverse (s : Prime → Bool) {a b : 𝔸ᶠ[ℚ]} (eq : a*b = 1) :
    factor s a * factor s b = 1 := by
  apply Subtype.ext
  funext w
  change evAt w (factor s a * factor s b) = evAt w (1 : 𝔸ᶠ[ℚ])
  rw [map_mul,factor_at,factor_at]
  split
  · rw [← map_mul,eq]
  rw [one_mul,map_one]

private def sliceAt (b : FiniteG) (s : Prime → Bool) : FiniteG :=
  let a := b.val.1
  let d := b.val.2
  ⟨(⟨block s a.val,block s a.inv,block_inverse s a.val_inv,block_inverse s a.inv_val⟩,
    ⟨factor s d.val,factor s d.inv,factor_inverse s d.val_inv,factor_inverse s d.inv_val⟩),by
    change (block s a.val)ᵀ * Matrix.J (Fin 2) _ * block s a.val = factor s d.val • Matrix.J (Fin 2) _
    apply ext_four
    intro w
    have mapScale (r : 𝔸ᶠ[ℚ]) :
        (r • Matrix.J (Fin 2) 𝔸ᶠ[ℚ]).map (evAt w) = evAt w r • Matrix.J (Fin 2) (At w) := by
      rw [← Matrix.map_J (Fin 2) (evAt w)]
      ext i j
      simp only [Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,map_mul]
    rw [Matrix.map_mul,Matrix.map_mul,Matrix.transpose_map,Matrix.map_J,block_at,
      mapScale,factor_at]
    split
    · have e : a.valᵀ * Matrix.J (Fin 2) _ * a.val = d.val • Matrix.J (Fin 2) _ := b.property
      have localEq := congrArg (fun m => Matrix.map m (evAt w)) e
      rw [Matrix.map_mul,Matrix.map_mul,Matrix.transpose_map,Matrix.map_J,mapScale] at localEq
      exact localEq
    rw [transpose_one,Matrix.one_mul,Matrix.mul_one,one_smul]⟩

private theorem select_at (b : FiniteG) (s : Prime → Bool) (w : Prime) :
    coordinates w (sliceAt b s) = if s w then coordinates w b else 1 := by
  change ((block s b.val.1.val).map (evAt w),evAt w (factor s b.val.2.val)) = _
  rw [block_at,factor_at]
  split <;> rfl

private theorem select_cont (b : FiniteG) : Continuous (sliceAt b) := by
  have mat (a : Four 𝔸ᶠ[ℚ]) : Continuous (fun s => block s a) :=
    (mask_cont.smul continuous_const).add ((continuous_const.sub mask_cont).smul continuous_const)
  have fac (a : 𝔸ᶠ[ℚ]) : Continuous (fun s => factor s a) :=
    (mask_cont.mul continuous_const).add (continuous_const.sub mask_cont)
  apply continuous_induced_rng.mpr
  apply continuous_prodMk.mpr
  exact ⟨Units.continuous_iff.mpr ⟨mat _, mat _⟩, Units.continuous_iff.mpr ⟨fac _, fac _⟩⟩

theorem outside_cylinder (K : Subgroup FiniteG) (op : IsOpen (K : Set FiniteG)) (b : FiniteG) :
    ∃ (s : Finset Prime) (k : K), ∀ w ∉ s, coordinates w b = coordinates w k.val := by
  let zero : Prime → Bool := fun _ => false
  let full : Prime → Bool := fun _ => true
  have atOne : sliceAt b zero = 1 := by
    apply coordinates_ext
    intro w
    rw [select_at,coordinates_one,if_neg (by decide : false ≠ true)]
  have near : sliceAt b ⁻¹' (K : Set FiniteG) ∈ 𝓝 zero :=
    (op.preimage (select_cont b)).mem_nhds (show sliceAt b zero ∈ K by rw [atOne]; exact K.one_mem)
  obtain ⟨I,hI⟩ := exists_finset_piecewise_mem_of_mem_nhds near full
  refine ⟨I,⟨sliceAt b (I.piecewise zero full),hI⟩,fun w hw => ?_⟩
  simp [select_at,Finset.piecewise,hw,full]

theorem finite_inputs (K : Subgroup FiniteG) (op : IsOpen (K : Set FiniteG))
    {p : ℕ} {bad : Finset (Surface.Place ℚ)} (b : FiniteG) : FiniteUse K p bad b := by
  obtain ⟨s,k,eq⟩ := outside_cylinder K op b
  apply (s.finite_toSet.preimage (place_inj (p := p) (bad := bad)).injOn).subset
  intro v hv
  exact by_contra fun miss => hv ⟨k,eq _ miss⟩

variable {p : ℕ} {bad : Finset (Surface.Place ℚ)} (K : Subgroup FiniteG)
  [∀ a, Fintype (Sheets K a)] (c : Label p bad → ℂ) (o : Ordering p bad)

private def Outside (s : Finset (Good p bad)) (w : List (Label p bad)) :=
  ∀ v ∈ w.map Prod.fst, v ∉ s

private def Reads (g : FiniteG → ℂ) :=
  ∀ b : FiniteG, ∃ s : Finset (Good p bad),
    ∀ w : List (Label p bad), Outside s w → Follows o w →
      ∑ i, g (b * endAt K w i) = (w.map c).prod * g b

private theorem translates_read {g q : FiniteG → ℂ} (base : Reads K c o g)
    (inside : q ∈ translates g) : Reads K c o q := by
  induction inside using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨a,rfl⟩ := hf
    intro b
    obtain ⟨s,eq⟩ := base (a*b)
    refine ⟨s,fun w away ord => ?_⟩
    simpa only [mul_assoc] using eq w away ord
  | zero =>
    intro b
    exact ⟨∅,fun w _ _ => by simp⟩
  | add f g _ _ hf hg =>
    intro b
    obtain ⟨s,es⟩ := hf b
    obtain ⟨t,et⟩ := hg b
    refine ⟨s ∪ t,fun w away ord => ?_⟩
    have hs : Outside s w := fun v h m => away v h (Finset.mem_union_left t m)
    have ht : Outside t w := fun v h m => away v h (Finset.mem_union_right s m)
    simp only [Pi.add_apply,Finset.sum_add_distrib,es w hs ord,et w ht ord,mul_add]
  | smul a f _ hf =>
    intro b
    obtain ⟨s,eq⟩ := hf b
    refine ⟨s,fun w away ord => ?_⟩
    simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,eq w away ord]
    exact mul_left_comm _ _ _

/-- The section is chosen once. At each adelic argument a single
finite set works simultaneously for all allowed orders and powers. -/
theorem frame_readings (op : IsOpen (K : Set FiniteG)) (raw : Ordering p bad)
    (L : (Stamp p bad →₀ ℂ) →ₗ[ℂ] ℂ) (pass : Fits K c L raw)
    (x y : ℝ) (f : sections K)
    (ext : f.val = extend x y (jointValue K (tensorTable K L)))
    (mark : f.val (point (origin x y)) = jointValue K (tensorTable K L))
    (laws : MarkedLaws K c o (point (origin x y)) f)
    (z : FrameOrbit ℚ) (b : FiniteG) :
    ∃ s : Finset (Good p bad), ∀ w : List (Label p bad),
      (∀ v ∈ w.map Prod.fst, v ∉ s) → Follows o w →
      (actWord K w f).val z b = (w.map c).prod * f.val z b := by
  let g := jointValue K (tensorTable K L)
  have base : Reads K c o g := by
    intro a
    have fin : FiniteUse K p bad a := finite_inputs K op a
    refine ⟨fin.toFinset,fun w away ord => ?_⟩
    have fresh (v) (h : v ∈ w.map Prod.fst) : Unused K v a :=
      by_contra fun ne => away v h (fin.mem_toFinset.mpr ne)
    have eq := tensor_action K c raw _ f L pass mark a fin w fresh
    rw [follows_action K c o _ f laws w ord,act_expansion,mark] at eq
    exact eq
  let u := source (point (origin x y)) z
  let pres : Presentation u z := Classical.choice (source_mem _ _)
  let a := (finiteMap ℚ pres.g)⁻¹
  let r := (z.val.2 / mu pres.g)^3 / pres.D.det^2
  have e (d) : f.val z d = r * profileAt u g (a*d) := by
    rw [ext,extend_at (u := u) rfl pres]
    rfl
  obtain ⟨s,eq⟩ := translates_read K c o base (profileAt_mem u g).1 (a*b)
  refine ⟨s,fun w away ord => ?_⟩
  rw [act_expansion]
  simp only [e,← mul_assoc a b,← Finset.mul_sum,eq w away ord]
  exact mul_left_comm _ _ _

/-- Retain the full incoming group element at one prime, including its
multiplier, and take the identity everywhere else. -/
def atSite (v : Good p bad) (b : FiniteG) : FiniteG :=
  sliceAt b (fun w => decide (w = placeOf v))

omit [∀ a, Fintype (Sheets K a)] in
theorem atSite_same (v : Good p bad) (b : FiniteG) :
    coordinates (placeOf v) (atSite v b) = coordinates (placeOf v) b := by
  simp [atSite,select_at]

omit [∀ a, Fintype (Sheets K a)] in
theorem atSite_else (v r : Good p bad) (ne : r ≠ v) (b : FiniteG) :
    coordinates (placeOf r) (atSite v b) = 1 := by
  have diff : placeOf r ≠ placeOf v := fun eq => ne (place_inj eq)
  simp [atSite,select_at,diff]

variable (L : (Stamp p bad →₀ ℂ) →ₗ[ℂ] ℂ)
  (z : FrameOrbit ℚ) (f : sections K)

private theorem separate_action (op : IsOpen (K : Set FiniteG)) (pass : Fits K c L o)
    (mark : f.val z = jointValue K (tensorTable K L))
    (v : Good p bad) (b e : FiniteG) (l r : K)
    (loc : coordinates (placeOf v) b = coordinates (placeOf v) (l.val*e*r.val))
    (other : ∀ a : Good p bad, a ≠ v → coordinates (placeOf a) e = 1)
    (u : List (Label p bad)) (active : ∀ a ∈ u, a.1 = v) :
    (actWord K u f).val z b =
      f.val z (b * (e*r.val)⁻¹) * (actWord K u f).val z e := by
  let d := b * (e*r.val)⁻¹
  have fresh : Unused K v d := by
    refine ⟨l,?_⟩
    unfold d
    rw [coordinates_mul,loc,← coordinates_mul,mul_assoc l.val,mul_inv_cancel_right]
  have split : b = d*e*r.val := by rw [mul_assoc]; exact (inv_mul_cancel_right b _).symm
  conv_lhs => rw [split,(actWord K u f).property.2.1 _ _ _ r.property]
  rw [act_expansion,act_expansion,mark,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have sep (a : Good p bad) : Unused K a d ∨ Unused K a (e * endAt K u i) := by
    by_cases h : a = v
    · subst a
      exact Or.inl fresh
    have miss : a ∉ u.map Prod.fst := by
      intro mem
      obtain ⟨j,hj,eq⟩ := List.mem_map.mp mem
      exact h (eq.symm.trans (active j hj))
    obtain ⟨k,hk⟩ := (absent_place K a u miss i).2
    exact Or.inr ⟨k,by rw [coordinates_mul,other a h,one_mul,hk]⟩
  rw [mul_assoc,jointValue,jointValue,jointValue,map_mul,
    tensor_split K c o L pass d _ (finite_inputs K op _) (finite_inputs K op _) sep,
    mul_mul_mul_comm]

/-- The exact factorization at arbitrary inputs, including arbitrary
repetitions of the active place. No division by a reading occurs. -/
theorem site_action (op : IsOpen (K : Set FiniteG)) (pass : Fits K c L o)
    (mark : f.val z = jointValue K (tensorTable K L))
    (v : Good p bad) (b : FiniteG) (u : List (Label p bad)) (active : ∀ a ∈ u, a.1 = v) :
    (actWord K u f).val z b =
      f.val z (b * (atSite v b)⁻¹) * (actWord K u f).val z (atSite v b) := by
  simpa only [Subgroup.coe_one,mul_one] using
    separate_action K c o L z f op pass mark v b (atSite v b) 1 1
      (by rw [Subgroup.coe_one,mul_one,one_mul,atSite_same])
      (fun a h => atSite_else v a h b) u active

theorem cell_action (op : IsOpen (K : Set FiniteG)) (compact : IsCompact (K : Set FiniteG))
    (pass : Fits K c L o) (mark : f.val z = jointValue K (tensorTable K L))
    (order : Ordering p bad) (laws : MarkedLaws K c order z f)
    (v : Good p bad) (j : Fin 3) (b : FiniteG) (l r : K)
    (loc : coordinates (placeOf v) b =
      coordinates (placeOf v) (l.val * heckeElement ℚ p bad (v,j) * r.val))
    (u : List (Label p bad)) (active : ∀ a ∈ u, a.1 = v)
    (ord : Follows order ((v,j)::u)) :
    (actWord K u f).val z b = (u.map c).prod * f.val z b := by
  let t := heckeElement ℚ p bad (v,j)
  have other (a : Good p bad) (ne : a ≠ v) : coordinates (placeOf a) t = 1 :=
    off_prime v _ (fun eq => ne (place_inj eq)) j
  have val := separate_action K c o L z f op pass mark v b t l r loc other
  have base := val [] (by simp)
  change f.val z b = f.val z (b * (t*r.val)⁻¹) * f.val z t at base
  let w : List (Label p bad) := [(v,j)]
  let i : Paths K w := (feed K (w.map (heckeElement ℚ p bad)) 1).1
  have nd : DistinctPlaces w := by simp [DistinctPlaces,w]
  have eh := endpoint_reading K compact c order z f _ mark laws w nd i u v active ord
  have atDiag := replay_reading K compact z f _ mark w nd i u v active
  have atBase := replay_reading K compact z f _ mark w nd i [] v (by simp)
  rw [show (w.map (heckeElement ℚ p bad)).prod = t from List.prod_singleton] at atBase atDiag
  change f.val z (endAt K w i) = f.val z t at atBase
  rw [atDiag,atBase] at eh
  rw [val u active,eh,base,mul_left_comm]

private theorem two_positions {α : Type} {l : List α} {a b : α} (eq : l.Perm [a,b]) :
    l = [a,b] ∨ l = [b,a] := by
  cases l with
  | nil => exact False.elim (by simpa using eq.length_eq)
  | cons x xs =>
    have hit := eq.mem_iff.mp List.mem_cons_self
    rcases List.mem_cons.mp hit with h|h
    · subst x
      exact Or.inl (congrArg (List.cons a) eq.cons_inv.eq_singleton)
    · obtain rfl := List.mem_singleton.mp h
      exact Or.inr (congrArg (List.cons x) (eq.trans (List.Perm.swap _ _ _)).cons_inv.eq_singleton)

/-- Use the chosen local order of the spin-middle row itself. -/
private theorem incoming_label (v : Good p bad) :
    ∃ j : Fin 3, j ≠ 0 ∧ ∀ k : Fin 3, Follows o [(v,j),(v,k)] := by
  have same (j k : Fin 3) (h : j = k ∨ k = 0) : Follows o [(v,j),(v,k)] := by
    apply follows_repeated
    intro r
    refine ⟨j,fun i hi => ?_⟩
    obtain ⟨hm,hr⟩ := List.mem_filter.mp hi
    obtain ⟨hm,nz⟩ := List.mem_filter.mp hm
    have num : i.2 = j := by
      rcases List.mem_cons.mp hm with h₁ | h₂
      · rw [h₁]
      rw [List.mem_singleton.mp h₂] at nz ⊢
      exact (h.resolve_right (of_decide_eq_true nz)).symm
    exact Prod.ext (of_decide_eq_true hr).symm num
  obtain ⟨s,hs⟩ := order_row o [(v,1),(v,2)] (by simp [Ordinary])
  have ready : Follows o (o.word s) := by
    refine ⟨s,?_⟩
    rw [noncentral,List.filter_eq_self.mpr (fun i hi => decide_eq_true (o.ordinary s i hi))]
    exact fun _ => rfl
  rcases two_positions hs with h|h
  · rw [h] at ready
    refine ⟨1,by decide,fun k => ?_⟩
    fin_cases k
    · exact same 1 0 (Or.inr rfl)
    · exact same 1 1 (Or.inl rfl)
    · exact ready
  rw [h] at ready
  refine ⟨2,by decide,fun k => ?_⟩
  fin_cases k
  · exact same 2 0 (Or.inr rfl)
  · exact ready
  · exact same 2 2 (Or.inl rfl)

def incomingAt (v : Good p bad) (j : Fin 3) (b : FiniteG) : Prop :=
  Unused K v b ∨ ∃ l r : K, coordinates (placeOf v) b =
    coordinates (placeOf v) (l.val * heckeElement ℚ p bad (v,j) * r.val)

/-- One simultaneous choice at all places. The output operator is
unrestricted, including at places that have already been used. -/
theorem simultaneous_inputs (op : IsOpen (K : Set FiniteG)) (compact : IsCompact (K : Set FiniteG))
    (pass : Fits K c L o) (mark : f.val z = jointValue K (tensorTable K L))
    (order : Ordering p bad) (laws : MarkedLaws K c order z f) :
    ∃ j : Good p bad → Fin 3, (∀ v, j v ≠ 0) ∧
      ∀ b : FiniteG, ∀ v : Good p bad, incomingAt K v (j v) b →
      ∀ k : Fin 3, (sectionHecke K (heckeElement ℚ p bad (v,k)) f).val z b =
        c (v,k) * f.val z b := by
  choose j nz next using incoming_label order
  refine ⟨j,nz,fun b v hb k => ?_⟩
  have one : actWord K [(v,k)] f = sectionHecke K (heckeElement ℚ p bad (v,k)) f := by
    rw [act_cons]
    rfl
  rcases hb with free|⟨l,r,loc⟩
  · have fresh (a) (ha : a ∈ [(v,k)].map Prod.fst) : Unused K a b := by
      rw [List.map_singleton,List.mem_singleton] at ha
      rw [ha]
      exact free
    have e := tensor_action K c o z f L pass mark b (finite_inputs K op b) _ fresh
    have read := laws.2.2.2.2.1 (v,k) 1
    rw [pow_one,pow_one] at read
    rw [one,read] at e
    exact e
  have e := cell_action K c o L z f op compact pass mark order laws v (j v) b l r loc
    [(v,k)] (by simp) (next v k)
  rw [one,List.map_singleton,List.prod_singleton] at e
  exact e

#print axioms finite_inputs
#print axioms frame_readings
#print axioms site_action
#print axioms cell_action
#print axioms simultaneous_inputs
end
end Foundations.NumberTheory.AbelianSurfaces.ATG
