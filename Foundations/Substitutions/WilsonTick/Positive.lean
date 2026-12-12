import Foundations.Substitutions.WilsonTick.Halves
import Foundations.Substitutions.WilsonTick.Positivity

/-! Reflection positivity of the Wilson law of the definition, for time reflection through two planes
of sites on a lattice of even time length. -/

namespace Foundations.Substitutions.WilsonTick

open MeasureTheory Set _root_.YangMills

noncomputable section

set_option linter.unusedSectionVars false

variable {g : GaugeGroup} {l : ℕ+} {h : ℕ} (half : (l : ℕ) = 2 * h)

abbrev SharedLinks (l : ℕ+) (h : ℕ) := {e : Link l // Shared h e}
abbrev UpperLinks (l : ℕ+) (h : ℕ) := {e : Link l // UpperOnly h e}

/-- Read the shared links, the upper links, and the reflection on the upper links. -/
def cut (U : Configuration g l) : (SharedLinks l h → g.image) × (UpperLinks l h → g.image) × (UpperLinks l h → g.image) :=
  (fun s => U s.1,fun a => U a.1,fun a => reflect U a.1)

open Classical in
/-- Put shared and upper links together, with the identity elsewhere. -/
def glue (s : SharedLinks l h → g.image) (a : UpperLinks l h → g.image) : Configuration g l := fun e =>
  if hs : Shared h e then s ⟨e,hs⟩ else if hu : UpperOnly h e then a ⟨e,hu⟩ else 1

/-- A function of the shared and upper links only. -/
def ReadsUpper (h : ℕ) {X : Type*} (F : Configuration g l → X) : Prop :=
  ∀ U V : Configuration g l, (∀ e, Shared h e ∨ UpperOnly h e → U e = V e) → F U = F V

theorem glue_cut (U : Configuration g l) (e : Link l) (he : Shared h e ∨ UpperOnly h e) :
    glue (cut (h := h) U).1 (cut (h := h) U).2.1 e = U e := by
  by_cases s : Shared h e
  · simp [glue,cut,s]
  · have u : UpperOnly h e := he.resolve_left s
    simp [glue,cut,s,u]

include half

theorem reflect_shared (U : Configuration g l) (e : Link l) (s : Shared h e) : reflect U e = U e := by
  rw [reflect_apply,if_neg s.1,shared_fixed half e s]

theorem glue_cut_reflect (U : Configuration g l) (e : Link l) (he : Shared h e ∨ UpperOnly h e) :
    glue (cut (h := h) U).1 (cut (h := h) U).2.2 e = reflect U e := by
  by_cases s : Shared h e
  · simp [glue,cut,s,reflect_shared half U e s]
  · have u : UpperOnly h e := he.resolve_left s
    simp [glue,cut,s,u]

theorem space_in (e : Link l) (t : e.2 ≠ timeAxis) (hv : (timeOf e.1).val ≤ h) : Shared h e ∨ UpperOnly h e := by
  by_cases z : (timeOf e.1).val = 0
  · exact Or.inl ⟨t,Or.inl z⟩
  · by_cases w : (timeOf e.1).val = h
    · exact Or.inl ⟨t,Or.inr w⟩
    · exact Or.inr (Or.inl ⟨t,by omega,by omega⟩)

theorem time_space (x : Site l) {i : Axis} (hi : i ≠ timeAxis) : timeOf (x + Pi.single i 1) = timeOf x := by
  simp only [timeOf,Pi.add_apply,single_time,if_neg hi,add_zero]

theorem time_up_val (x : Site l) (hv : (timeOf x).val < h) : (timeOf (x + Pi.single timeAxis 1)).val = (timeOf x).val + 1 := by
  have lt := val_lt half x
  have lp := l.pos
  have e : timeOf (x + Pi.single timeAxis 1) = timeOf x + 1 := by simp [timeOf]
  rw [e,ZMod.val_add,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt (a := 1) (by omega),Nat.mod_eq_of_lt (by omega)]

/-- A face with a share in the upper half reads only shared and upper links. -/
theorem face_upper (p : Site l × Directions) (hp : share h p ≠ 0) (U V : Configuration g l)
    (agree : ∀ e, Shared h e ∨ UpperOnly h e → U e = V e) : faceEnergy U p = faceEnergy V p := by
  obtain ⟨x,⟨⟨i,j⟩,ij⟩⟩ := p
  have ni : i ≠ timeAxis := lt_not_time ij
  have lt := val_lt half x
  by_cases tj : j = timeAxis
  · subst tj
    have v : (timeOf x).val < h := by
      by_contra c
      exact hp (by simp [share,c])
    have a : U (x,i) = V (x,i) := agree _ (space_in half _ ni (by show (timeOf x).val ≤ h; omega))
    have d : U (x,timeAxis) = V (x,timeAxis) := agree _ (Or.inr (Or.inr ⟨rfl,v⟩))
    have b : U (x + Pi.single i 1,timeAxis) = V (x + Pi.single i 1,timeAxis) :=
      agree _ (Or.inr (Or.inr ⟨rfl,by show (timeOf (x + Pi.single i 1)).val < h; rw [time_space half x ni]; exact v⟩))
    have c : U (x + Pi.single timeAxis 1,i) = V (x + Pi.single timeAxis 1,i) :=
      agree _ (space_in half _ ni (by show (timeOf (x + Pi.single timeAxis 1)).val ≤ h; rw [time_up_val half x v]; omega))
    simp only [faceEnergy,plaquette,a,b,c,d]
  · have nj : j ≠ timeAxis := tj
    have v : (timeOf x).val ≤ h := by
      by_contra c
      exact hp (by simp only [share,if_neg tj]; split_ifs <;> first | omega | rfl)
    have a : U (x,i) = V (x,i) := agree _ (space_in half _ ni v)
    have d : U (x,j) = V (x,j) := agree _ (space_in half _ nj v)
    have b : U (x + Pi.single i 1,j) = V (x + Pi.single i 1,j) := agree _ (space_in half _ nj (by show (timeOf (x + Pi.single i 1)).val ≤ h; rw [time_space half x ni]; exact v))
    have c : U (x + Pi.single j 1,i) = V (x + Pi.single j 1,i) := agree _ (space_in half _ ni (by show (timeOf (x + Pi.single j 1)).val ≤ h; rw [time_space half x nj]; exact v))
    simp only [faceEnergy,plaquette,a,b,c,d]

theorem upper_reads : ReadsUpper h (upper (g := g) (l := l) h) := by
  intro U V agree
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : share h p = 0
  · rw [hp,zero_mul,zero_mul]
  · rw [face_upper half p hp U V agree]

section Measure

variable (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure]

open Classical in
/-- Reading shared links, upper links, and mirrored lower links keeps the product of Haar measures. -/
theorem read_preserving : MeasurePreserving
    (fun U : Configuration g l => ((fun s : SharedLinks l h => U s.1),(fun a : UpperLinks l h => U a.1),
      (fun a : UpperLinks l h => U (reflLink a.1))))
    (Measure.pi fun _ : Link l => haar)
    ((Measure.pi fun _ : SharedLinks l h => haar).prod ((Measure.pi fun _ : UpperLinks l h => haar).prod (Measure.pi fun _ : UpperLinks l h => haar))) := by
  classical
  let E := linkSplit (h := h) half
  have p1 := measurePreserving_piCongrLeft (fun _ : SharedLinks l h ⊕ (UpperLinks l h ⊕ UpperLinks l h) => haar) E
  have p2 := measurePreserving_sumPiEquivProdPi (fun _ : SharedLinks l h ⊕ (UpperLinks l h ⊕ UpperLinks l h) => haar)
  have p3 := (MeasurePreserving.id (Measure.pi fun _ : SharedLinks l h => haar)).prod
    (measurePreserving_sumPiEquivProdPi (fun _ : UpperLinks l h ⊕ UpperLinks l h => haar))
  have all := p3.comp (p2.comp p1)
  have pc : ∀ (U : Configuration g l) j, MeasurableEquiv.piCongrLeft (fun _ => g.image) E U j = U (E.symm j) := by
    intro U j
    have q := MeasurableEquiv.piCongrLeft_apply_apply E (β := fun _ => g.image) (U : Link l → g.image) (E.symm j)
    rwa [Equiv.apply_symm_apply] at q
  convert all using 1
  funext U
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext s
    exact (pc U (.inl s)).symm
  · funext a
    exact (pc U (.inr (.inl a))).symm
  · funext a
    exact (pc U (.inr (.inr a))).symm

open Classical in
theorem cut_preserving : MeasurePreserving (cut (g := g) (l := l) (h := h)) (Measure.pi fun _ : Link l => haar)
    ((Measure.pi fun _ : SharedLinks l h => haar).prod ((Measure.pi fun _ : UpperLinks l h => haar).prod (Measure.pi fun _ : UpperLinks l h => haar))) := by
  have flipT : MeasurePreserving (fun (b : UpperLinks l h → g.image) (a : UpperLinks l h) => (fun a (u : g.image) => if a.1.2 = timeAxis then u⁻¹ else u) a (b a))
      (Measure.pi fun _ : UpperLinks l h => haar) (Measure.pi fun _ : UpperLinks l h => haar) := by
    refine measurePreserving_pi (f := fun (a : UpperLinks l h) (u : g.image) => if a.1.2 = timeAxis then u⁻¹ else u) (fun _ : UpperLinks l h => haar) (fun _ : UpperLinks l h => haar) fun a => ?_
    by_cases t : a.1.2 = timeAxis
    · simp only [t,if_true]; exact Measure.measurePreserving_inv haar
    · simp only [t,if_false]; exact MeasurePreserving.id haar
  have all := ((MeasurePreserving.id _).prod ((MeasurePreserving.id _).prod flipT)).comp (read_preserving half haar)
  convert all using 1
  funext U
  refine Prod.ext rfl (Prod.ext rfl ?_)
  funext a
  simp only [cut,Function.comp_apply,Prod.map_apply,id]
  rw [reflect_apply]

end Measure

omit half in
theorem share_bounds (p : Site l × Directions) : 0 ≤ share h p ∧ share h p ≤ 1 := by
  unfold share
  split_ifs <;> norm_num

omit half in
theorem face_bound (U : Configuration g l) (p : Site l × Directions) : |faceEnergy U p| ≤ 2 := by
  have n : (0:ℝ) < ((g.n+1 : ℕ) : ℝ) := by positivity
  have t := trace_bound (plaquette U p.1 p.2.val.1 p.2.val.2)
  have q : |((mat (plaquette U p.1 p.2.val.1 p.2.val.2)).trace).re / ((g.n+1 : ℕ) : ℝ)| ≤ 1 := by
    rw [abs_div,abs_of_pos n,div_le_one n]
    exact t
  unfold faceEnergy
  have := abs_sub (1:ℝ) (((plaquette U p.1 p.2.val.1 p.2.val.2).val.val.trace).re / ((g.n+1 : ℕ) : ℝ))
  simp only [mat] at q
  rw [abs_one] at this
  linarith

omit half in
theorem face_continuous (p : Site l × Directions) : Continuous fun U : Configuration g l => faceEnergy U p := by
  refine continuous_const.sub (Continuous.div_const (Complex.continuous_re.comp (Continuous.matrix_trace ?_)) _)
  have h : Continuous fun U : Configuration g l => plaquette U p.1 p.2.val.1 p.2.val.2 := by
    unfold plaquette
    fun_prop
  exact mat_continuous.comp h

omit half in
theorem upper_continuous : Continuous (upper (g := g) (l := l) h) :=
  continuous_finsetSum _ fun p _ => continuous_const.mul (face_continuous p)

omit half in
theorem upper_bound (U : Configuration g l) : |upper h U| ≤ ∑ _p : Site l × Directions, (2:ℝ) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  rw [abs_mul,abs_of_nonneg (share_bounds p).1]
  exact (mul_le_mul (share_bounds p).2 (face_bound U p) (abs_nonneg _) zero_le_one).trans (by norm_num)

omit half in
open Classical in
theorem glue_measurable : Measurable fun z : (SharedLinks l h → g.image) × (UpperLinks l h → g.image) => (glue z.1 z.2 : Configuration g l) := by
  refine measurable_pi_lambda _ fun e => ?_
  by_cases s : Shared h e
  · simp only [glue,s,dite_true]; exact (measurable_pi_apply _).comp measurable_fst
  · by_cases u : UpperOnly h e
    · simp only [glue,s,u,dite_true,dite_false]; exact (measurable_pi_apply _).comp measurable_snd
    · simp only [glue,s,u,dite_false]; exact measurable_const

open Classical in
set_option maxHeartbeats 1000000 in
/-- Reflection positivity of the Wilson law of the definition. -/
theorem reflection_positive (haar : Measure g.image) [IsProbabilityMeasure haar] [haar.IsHaarMeasure] (β : ℝ)
    (F : Configuration g l → ℂ) (mF : Measurable F) (C : ℝ) (bF : ∀ U, ‖F U‖ ≤ C) (reads : ReadsUpper h F) :
    ∃ r : ℝ, 0 ≤ r ∧ ∫ U, (starRingEnd ℂ) (F (reflect U)) * F U ∂wilsonLaw g l β haar = r := by
  obtain ⟨Z,hZ⟩ : ∃ Z, Z = partition haar l β := ⟨_,rfl⟩
  have Zp : 0 < Z := hZ ▸ partition_pos haar β
  obtain ⟨f,hf⟩ : ∃ f : (SharedLinks l h → g.image) → (UpperLinks l h → g.image) → ℂ, f = fun s a => F (glue s a) := ⟨_,rfl⟩
  obtain ⟨hh,hhh⟩ : ∃ hh : (SharedLinks l h → g.image) → (UpperLinks l h → g.image) → ℝ,
      hh = fun s a => Real.exp (-β * upper h (glue s a)) := ⟨_,rfl⟩
  have mf : Measurable (Function.uncurry f) := by rw [hf]; exact mF.comp glue_measurable
  have mh : Measurable (Function.uncurry hh) := by
    rw [hhh]; exact ((upper_continuous.measurable.comp glue_measurable).const_mul (-β)).exp
  have bh : ∀ s a, |hh s a| ≤ Real.exp (|β| * ∑ _p : Site l × Directions, (2:ℝ)) := fun s a => by
    rw [hhh,Real.abs_exp]
    refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
    rw [abs_mul,abs_neg]
    exact mul_le_mul_of_nonneg_left (upper_bound _) (abs_nonneg _)
  obtain ⟨G,hG⟩ : ∃ G : (SharedLinks l h → g.image) × (UpperLinks l h → g.image) × (UpperLinks l h → g.image) → ℂ,
      G = fun z => ((Z⁻¹ : ℝ) : ℂ) * ((starRingEnd ℂ) (f z.1 z.2.2) * f z.1 z.2.1 * ((hh z.1 z.2.1 * hh z.1 z.2.2 : ℝ) : ℂ)) := ⟨_,rfl⟩
  have point : ∀ U : Configuration g l, ((Real.exp (-β * wilsonEnergy U) / Z).toNNReal) • ((starRingEnd ℂ) (F (reflect U)) * F U) = G (cut U) := by
    intro U
    have F1 : F U = f (cut (h := h) U).1 (cut (h := h) U).2.1 := by rw [hf]; exact reads _ _ fun e he => (glue_cut U e he).symm
    have F2 : F (reflect U) = f (cut (h := h) U).1 (cut (h := h) U).2.2 := by
      rw [hf]; exact reads _ _ fun e he => (glue_cut_reflect half U e he).symm
    have W1 : upper h U = upper h (glue (cut (h := h) U).1 (cut (h := h) U).2.1) := upper_reads half _ _ fun e he => (glue_cut U e he).symm
    have W2 : upper h (reflect U) = upper h (glue (cut (h := h) U).1 (cut (h := h) U).2.2) :=
      upper_reads half _ _ fun e he => (glue_cut_reflect half U e he).symm
    have dens : Real.exp (-β * wilsonEnergy U) / Z = Z⁻¹ * (hh (cut (h := h) U).1 (cut (h := h) U).2.1 * hh (cut (h := h) U).1 (cut (h := h) U).2.2) := by
      rw [hhh]
      simp only
      rw [← W1,← W2,← Real.exp_add,energy_split half U,div_eq_inv_mul]
      congr 2
      ring
    rw [NNReal.smul_def,Real.coe_toNNReal _ (div_nonneg (Real.exp_pos _).le Zp.le),dens,F1,F2,hG]
    simp only [Complex.real_smul]
    push_cast
    ring
  have law : wilsonLaw g l β haar = (Measure.pi fun _ : Link l => haar).withDensity fun U => ((Real.exp (-β * wilsonEnergy U) / Z).toNNReal : ENNReal) := by
    rw [hZ]; rfl
  have mρ : Measurable fun U : Configuration g l => (Real.exp (-β * wilsonEnergy U) / Z).toNNReal :=
    (((energy_continuous.measurable.const_mul (-β)).exp).div_const Z).real_toNNReal
  rw [law,integral_withDensity_eq_integral_smul mρ]
  simp only [point]
  have mG : Measurable G := by
    have m1 : Measurable fun z : (SharedLinks l h → g.image) × (UpperLinks l h → g.image) × (UpperLinks l h → g.image) => Function.uncurry f (z.1,z.2.2) :=
      mf.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
    have m2 : Measurable fun z : (SharedLinks l h → g.image) × (UpperLinks l h → g.image) × (UpperLinks l h → g.image) => Function.uncurry f (z.1,z.2.1) :=
      mf.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    have m3 : Measurable fun z : (SharedLinks l h → g.image) × (UpperLinks l h → g.image) × (UpperLinks l h → g.image) => Function.uncurry hh (z.1,z.2.1) :=
      mh.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    have m4 : Measurable fun z : (SharedLinks l h → g.image) × (UpperLinks l h → g.image) × (UpperLinks l h → g.image) => Function.uncurry hh (z.1,z.2.2) :=
      mh.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
    simp only [Function.uncurry_apply_pair] at m1 m2 m3 m4
    rw [hG]
    exact measurable_const.mul (((Complex.continuous_conj.measurable.comp m1).mul m2).mul (Complex.measurable_ofReal.comp (m3.mul m4)))
  have cp := cut_preserving half haar
  rw [← integral_map cp.measurable.aemeasurable mG.aestronglyMeasurable,cp.map_eq,hG,integral_const_mul]
  obtain ⟨r,r0,hr⟩ := pairing_nonneg (Measure.pi fun _ : SharedLinks l h => haar) (Measure.pi fun _ : UpperLinks l h => haar) f hh mf mh
    C (Real.exp (|β| * ∑ _p : Site l × Directions, (2:ℝ))) (fun s a => by rw [hf]; exact bF _) bh
  refine ⟨Z⁻¹ * r,mul_nonneg (inv_nonneg.mpr Zp.le) r0,?_⟩
  rw [hr]
  push_cast
  rfl

end

end Foundations.Substitutions.WilsonTick
