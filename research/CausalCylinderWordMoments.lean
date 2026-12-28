import research.CausalCylinderWordAxioms

namespace NativePisotInterface.Singular.Past.Wilson.SpaceTime.Words
open YangMills Filter Topology
open scoped Classical InnerProductSpace
open Foundations.Substitutions.YangMills.Spectral
  (Motion slide slide_add coordinates testMove test_mul test_one test_formula)
noncomputable section


variable {L : FieldLabels} {H : HilbertSpace}
  {T : TranslationAction H} {A : Labels L}

def reverseWord (J : L.carrier →ₛₗ[starRingEnd ℂ] L.carrier) (w : Word L) : Word L :=
  w.reverse.map (fun z => (J z.1,conjugateTest z.2))

theorem reverse_cons (J : L.carrier →ₛₗ[starRingEnd ℂ] L.carrier)
    (a : L.carrier) (f : TestFunction) (w : Word L) :
    reverseWord J ((a,f)::w) = reverseWord J w ++ [(J a,conjugateTest f)] := by
  simp [reverseWord]

theorem continuous_gram {X : Type} [TopologicalSpace X] (v : X → H.carrier)
    (h : Continuous fun z : X × X => ⟪v z.1,v z.2⟫_ℂ) : Continuous v := by
  apply continuous_iff_continuous_dist.mpr
  have d : Continuous (fun x => ⟪v x,v x⟫_ℂ) := h.comp (continuous_id.prodMk continuous_id)
  have c : Continuous (fun z : X × X =>
      (⟪v z.1,v z.1⟫_ℂ - ⟪v z.1,v z.2⟫_ℂ -
       (⟪v z.2,v z.1⟫_ℂ - ⟪v z.2,v z.2⟫_ℂ)).re) :=
    Complex.continuous_re.comp ((d.fst'.sub h).sub ((h.comp continuous_swap).sub d.snd'))
  refine c.sqrt.congr fun z => ?_
  rw [← inner_sub_right,← inner_sub_right,← inner_sub_left,inner_self_eq_norm_sq_to_K,
      dist_eq_norm]
  change Real.sqrt (((‖v z.1 - v z.2‖:ℂ)^2).re) = _
  rw [← Complex.ofReal_pow,Complex.ofReal_re,Real.sqrt_sq (norm_nonneg _)]

/-- All comparisons are made in the same recorded space with a single
ordered scalar reading. The functions indexed by words are vectors. -/
structure Moments (T : TranslationAction H) (A : Labels L) where
  v : Word L → H.carrier
  dense : DenseRange (Finsupp.linearCombination ℂ v)
  J : L.carrier →ₛₗ[starRingEnd ℂ] L.carrier
  commute : ∀ g a, J (A.op g a) = A.op g (J a)
  value : Word L → ℂ
  pair : ∀ w u, ⟪v w,v u⟫_ℂ = value (reverseWord J w ++ u)
  invariant : ∀ g w, value (changeWord A g w) = value w
  moving : ∀ w, Continuous fun z : Motion × Motion =>
    value (reverseWord J (changeWord A z.1 w) ++ changeWord A z.2 w)
  placement : ∀ p w, ⟪v (changeWord A (slide p) w), T.operator p (v w)⟫_ℂ =
    value (reverseWord J w ++ w)
  element : Word L → Word L → L.carrier →ₗ[ℂ] TestFunction →ₗ[ℂ] ℂ
  atSlot : ∀ u w a f, value (u ++ (a,f)::w) = element u w a f
  testing : ∀ w a, Continuous fun z : TestFunction × TestFunction =>
    value (reverseWord J ((a,z.1)::w) ++ (a,z.2)::w)

namespace Moments
variable (M : Moments T A)

theorem star_change (g : Motion) (w : Word L) :
    reverseWord M.J (changeWord A g w) = changeWord A g (reverseWord M.J w) := by
  have conj (f : TestFunction) : testMove g (conjugateTest f) = conjugateTest (testMove g f) := by
    ext z
    change testMove g (conjugateTest f) z = star (testMove g f z)
    rw [test_formula,test_formula]
    rfl
  simp only [reverseWord,changeWord,← List.map_reverse,List.map_map,Function.comp_def,M.commute,conj]

theorem gram (g : Motion) (a b : Word L) :
    ⟪M.v (changeWord A g a),M.v (changeWord A g b)⟫_ℂ = ⟪M.v a,M.v b⟫_ℂ := by
  rw [M.pair,M.pair,M.star_change]
  exact (congrArg M.value (List.map_append.symm)).trans (M.invariant g _)

theorem translation (p : Spacetime) (w : Word L) :
    M.v (changeWord A (slide p) w) = T.operator p (M.v w) := by
  let u := M.v (changeWord A (slide p) w)
  let v := T.operator p (M.v w)
  have a : ⟪u,u⟫_ℂ = ⟪u,v⟫_ℂ := (M.gram _ _ _).trans
    ((M.pair w w).trans (M.placement p w).symm)
  have b : ⟪v,u⟫_ℂ = ⟪v,v⟫_ℂ := by
    rw [← inner_conj_symm v u,← a,inner_conj_symm]
    exact (M.gram _ _ _).trans ((Connected.shiftIso T p).inner_map_map _ _).symm
  apply sub_eq_zero.mp
  apply inner_self_eq_zero (𝕜 := ℂ) |>.mp
  change ⟪u-v,u-v⟫_ℂ = 0
  rw [inner_sub_left,inner_sub_right,inner_sub_right,a,b,sub_self,sub_self,sub_self]

def orbit : Orbit T A where
  vector := M.v
  dense := M.dense
  gram := M.gram
  cont w := continuous_gram (H := H) _ ((M.moving w).congr fun _ => (M.pair _ _).symm)
  translate := M.translation


theorem ext_right (x y : H.carrier) (h : ∀ u, ⟪M.v u,x⟫_ℂ = ⟪M.v u,y⟫_ℂ) : x = y := by
  apply M.orbit.separate
  intro w
  change ⟪x,M.v w⟫_ℂ = ⟪y,M.v w⟫_ℂ
  rw [← inner_conj_symm x (M.v w),← inner_conj_symm y (M.v w),h]

def prepend (w : Word L) : L.carrier →ₗ[ℂ] TestFunction →ₗ[ℂ] H.carrier where
  toFun a :=
    { toFun := fun f => M.v ((a,f)::w)
      map_add' := by
        intro f k
        apply M.ext_right
        intro u
        rw [inner_add_right,M.pair,M.pair,M.pair,M.atSlot,M.atSlot,M.atSlot,map_add]
      map_smul' := by
        intro c f
        apply M.ext_right
        intro u
        rw [RingHom.id_apply,inner_smul_right,M.pair,M.pair,M.atSlot,M.atSlot,map_smul,smul_eq_mul] }
  map_add' := by
    intro a b
    apply LinearMap.ext
    intro f
    apply M.ext_right
    intro u
    change ⟪M.v u,M.v ((a+b,f)::w)⟫_ℂ = ⟪M.v u,M.v ((a,f)::w) + M.v ((b,f)::w)⟫_ℂ
    rw [inner_add_right,M.pair,M.pair,M.pair,M.atSlot,M.atSlot,M.atSlot,map_add,LinearMap.add_apply]
  map_smul' := by
    intro c a
    apply LinearMap.ext
    intro f
    apply M.ext_right
    intro u
    change ⟪M.v u,M.v ((c • a,f)::w)⟫_ℂ = ⟪M.v u,c • M.v ((a,f)::w)⟫_ℂ
    rw [inner_smul_right,M.pair,M.pair,M.atSlot,M.atSlot,map_smul,LinearMap.smul_apply,smul_eq_mul]

def readings : Readings M.orbit where
  adj := M.J
  prepend := M.prepend
  exact_read _ _ _ := rfl
  cont w a := continuous_gram (H := H) _ ((M.testing w a).congr fun _ => (M.pair _ _).symm)
  reverse w u a f := by
    change ⟪M.v ((a,f)::w),M.v u⟫_ℂ = ⟪M.v w,M.v ((M.J a,conjugateTest f)::u)⟫_ℂ
    rw [M.pair,M.pair,reverse_cons,List.append_assoc]
    rfl

def Local : Prop :=
  ∀ a b f k, FieldSystem.SpacelikeSeparated f k → ∀ u w,
    M.value (u ++ (a,f)::(b,k)::w) = M.value (u ++ (b,k)::(a,f)::w)

theorem exchange (h : M.Local) : M.orbit.Exchange := by
  intro a b f k sep w u
  have e : ⟪M.v u,M.v ((a,f)::(b,k)::w)⟫_ℂ = ⟪M.v u,M.v ((b,k)::(a,f)::w)⟫_ℂ := by
    rw [M.pair,M.pair,h a b f k sep]
  exact (inner_conj_symm _ _).symm.trans ((congrArg star e).trans (inner_conj_symm _ _))

theorem boundary {n : ℕ} (l : Fin n → L.carrier) (f : Fin n → TestFunction) :
    M.readings.theory.fields.vacuumExpectation l f =
      M.value (List.ofFn fun i => (l i,f i)) :=
  (M.readings.expectation l f).trans (M.pair [] _)


theorem prefix_zero (u w : Word L) (hz : M.v w = 0) : M.v (u ++ w) = 0 := by
  induction u with
  | nil => exact hz
  | cons a u ih =>
    have z : M.orbit.node (u ++ w) = 0 := Subtype.ext ih
    have h := M.readings.letter a.1 a.2 (u ++ w)
    rw [z,map_zero] at h
    exact congrArg Subtype.val h.symm

def Detects : Prop := ∀ a : L.carrier, a ≠ 0 → ∃ f u w, M.value (u ++ (a,f)::w) ≠ 0

theorem faithful (h : M.Detects) : M.readings.theory.fields.Faithful := by
  apply M.readings.faithful
  intro a ha
  obtain ⟨f,u,w,e⟩ := h a ha
  refine ⟨f,w,fun hz => e ?_⟩
  have eq := M.pair [] (u ++ (a,f)::w)
  rw [M.prefix_zero u _ hz,inner_zero_right] at eq
  exact eq.symm

theorem swap_iff : M.Local ↔ M.readings.theory.W3 := by
  refine ⟨fun h => M.readings.locality (M.exchange h),?_⟩
  intro law a b f k sep u w
  have h : M.orbit.act a f (M.orbit.act b k (M.orbit.node w)) =
      M.orbit.act b k (M.orbit.act a f (M.orbit.node w)) :=
    law.locality a b f k sep _
  rw [M.readings.letter,M.readings.letter,M.readings.letter,M.readings.letter] at h
  have append (v : Word L) : M.orbit.node (v ++ (a,f)::(b,k)::w) =
      M.orbit.node (v ++ (b,k)::(a,f)::w) := by
    induction v with
    | nil => exact h
    | cons z v ih =>
      rw [List.cons_append,List.cons_append,← M.readings.letter z.1 z.2,
        ← M.readings.letter z.1 z.2,ih]
  have eq : M.v (u ++ (a,f)::(b,k)::w) = M.v (u ++ (b,k)::(a,f)::w) :=
    congrArg Subtype.val (append u)
  exact (M.pair [] _).symm.trans ((congrArg (fun z => ⟪M.v [],z⟫_ℂ) eq).trans (M.pair [] _))

end Moments
#print axioms Moments.readings
#print axioms Moments.boundary
#print axioms Moments.swap_iff
#print axioms Moments.faithful

end
end NativePisotInterface.Singular.Past.Wilson.SpaceTime.Words

