import research.CausalCylinderMovingCut

namespace NativePisotInterface.Singular.Past.Wilson.Orbit
open MeasureTheory Filter Topology YangMills Foundations.Substitutions.WilsonTick
open CloverNative Bands Bands.Wordwise CloverNative.Assembly
open scoped Classical
noncomputable section
variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ} {d : ℕ}

/-- The scalar trace insertion averages all orientations at its original
normalization. The independently normalized axial channel stays fixed. -/
def center : Token → Token
  | .inl (.inl (.trace c)) => .inl (.inr c)
  | v => v

def lattice (g : GaugeGroup) (slope : ℝ) : WilsonFamily g :=
  { family g slope with
    insertion := fun N p v => (family g slope).insertion N p (center v) }

abbrev meshModel (g : GaugeGroup) (slope : ℝ) (m : ℕ → ℕ) (hm : StrictMono m) :=
  refineWilsonMesh (lattice g slope) m hm

theorem regular_mesh (g : GaugeGroup) (hs : 0 < slope) (hm : StrictMono m) :
    WilsonRegularity (meshModel g slope m hm) := by
  apply refineWilsonMesh_regular _ hm
  have reg := regular g hs
  exact ⟨reg.running,fun N p v => reg.continuous N p (center v),
    fun N p v => reg.invariant N p (center v),fun v => reg.localSupport (center v)⟩

theorem trace_at (g : GaugeGroup) (slope : ℝ) (N p : ℕ) (c : ℂ)
    (x : Site (ravelLattice g slope N p)) (U : Configuration g (ravelLattice g slope N p)) :
    (lattice g slope).insertion N p (.inl (.inl (.trace c))) x U =
      c * Complex.ofReal (traceNormalization g slope N *
        ((∑ b : AxisBits, signedSlice b x U)/16 - sliceMean (CloverNative.law g slope N p))) := by
  rw [← clover_as_slices]
  rfl

theorem axial_exact (g : GaugeGroup) (slope c : ℝ) (N p n : ℕ) :
    ((lattice g slope).finiteMoment N p (labels c)
      ![tsite (ravelLattice g slope N p) n,0]).re = axial g slope c N p n := rfl

def placeLetter : Letter → Letter
  | some (some none) => some none
  | a => a

def centeredAnswers (D : Answers) : Answers :=
  fun n a => D n (placeLetter ∘ a)

theorem coeff_transport (v : Token) (a : Letter) :
    coeff (center v) a = ∑ b : Letter, if placeLetter b = a then coeff v b else 0 := by
  rw [Fintype.sum_option,Fintype.sum_option,Fintype.sum_option]
  rcases a with _|(_|(_|a)) <;>
    simp [placeLetter,coeff,traceCoefficient,center] <;>
    rcases v with ((v|c)|c) <;> try cases v
  all_goals simp

theorem extend_center (D : Answers) (w : Fin d → Token) (x : Points d) :
    Wordwise.extend D (center ∘ w) x = Wordwise.extend (centeredAnswers D) w x := by
  have key (a : Letters d) : Bands.weight (center ∘ w) a =
      ∑ b : Letters d, if placeLetter ∘ b = a then Bands.weight w b else 0 := by
    unfold Bands.weight
    simp_rw [Function.comp_apply,coeff_transport]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases e : placeLetter ∘ b = a
    · rw [if_pos e]
      exact Finset.prod_congr rfl fun j _ => if_pos (congrFun e j)
    rw [if_neg e]
    obtain ⟨j,ne⟩ := Function.ne_iff.mp e
    exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg ne)
  unfold Wordwise.extend
  simp_rw [key,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [ite_mul,centeredAnswers]


theorem safe_support (v : Fin d → Token) (a : Letters d)
    (nz : Bands.weight (center ∘ v) a ≠ 0) (i : Fin d) :
    promote (a i) ≠ traceLetter := by
  intro bad
  have e : a i = traceLetter := by
    cases h : a i with
    | none => simp [h,promote,traceLetter] at bad
    | some x =>
      cases x with
      | none => simp [h,promote,traceLetter] at bad
      | some x => simpa [h,promote,traceLetter] using bad
  apply nz
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rw [Function.comp_apply,e]
  rcases v i with ((j|c)|c)
  · cases j <;> rfl
  · rfl
  · rfl

variable (S : Row g slope m o hm F)

theorem low_words (le : d ≤ 2)
    (v : Fin d → Token) (t : WilsonFamily.SeparatedTest d) :
    ReadLimit g slope m o (center ∘ v) (Wordwise.extend (centeredAnswers S.answers) v) t := by
  rw [← show Wordwise.extend S.answers (center ∘ v) =
    Wordwise.extend (centeredAnswers S.answers) v from funext (extend_center _ _)]
  by_cases two : d = 2
  · subst d
    exact S.pairs _ t (Or.inl (safe_support v))
  apply S.mobile
  intro a nz
  by_cases plain : ∀ j, ∃ u, a j = plaq u
  · choose f hit using plain
    exact Or.inl ⟨f,funext hit⟩
  obtain ⟨i,marked⟩ := not_forall.mp plain
  have only (j : Fin d) : j = i := Fin.ext (by omega)
  have scaled : Scaled (promote (a i)) := by
    rcases eq : a i with _|(_|(_|u))
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact (marked ⟨u,eq⟩).elim
  let r := traceRadius / 2
  have arc (p : ℕ) : InArc i t p r := by
    intro y _
    refine ⟨r,le_rfl,?_,fun j ne => (ne (only j)).elim⟩
    exact (add_halves traceRadius).trans_le
      (radius_lt.le.trans (le_add_of_nonneg_left (Nat.cast_nonneg p)))
  exact Or.inr ⟨i,⟨scaled,fun j ne => (ne (only j)).elim⟩,Or.inl
    ⟨fun p _ => ⟨r,half_pos radius_pos,(half_lt_self radius_pos).le,arc p⟩,
     r,half_pos radius_pos,(half_lt_self radius_pos).le,Eventually.of_forall fun j => arc (o j)⟩⟩

/-- All separated tests through two insertions, including equal time.
The outer order is chosen after the common mesh. -/
theorem low_convergence (le : d ≤ 2)
    (v : Fin d → Token) (t : WilsonFamily.SeparatedTest d) :
    (∀ᶠ l in atTop, (meshModel g slope m hm).suitable (o l) t) ∧
    ∃ row : ℕ → ℂ, (∀ p, (meshModel g slope m hm).suitable p t →
      Tendsto (fun j => (meshModel g slope m hm).smear j p v t) atTop (𝓝 (row p))) ∧
      Tendsto (fun l => row (o l)) atTop
        (𝓝 (∫ x, t x * Wordwise.extend (centeredAnswers S.answers) v x)) :=
  (low_words S le v t).2

def transport (T : Hierarchy (model g slope m hm)) :
    Hierarchy (meshModel g slope m hm) where
  H := T.H
  labels := T.labels
  theory := T.theory
  Field := T.Field
  toLabel := T.toLabel
  project := T.project
  Character := T.Character
  phaseMeasure := T.phaseMeasure
  selected := T.selected
  correlation := T.correlation
  continuation := T.continuation
  Channel := T.Channel
  actor := T.actor
  coefficient := T.coefficient
  centeredTrace := T.centeredTrace

variable {T : Hierarchy (model g slope m hm)}

theorem transport_reconstruction (h : T.Reconstructed) :
    (transport T).Reconstructed :=
  ⟨h.axioms,h.faithful,h.injective,h.acts,h.covers,h.represents,h.normalized,
    h.fullSupport,h.permutation,h.smooth,h.characterContinuity,h.mixture,
    h.analytic,h.root,h.boundary⟩

theorem transport_ope (h : T.OperatorProductExpansion) :
    (transport T).OperatorProductExpansion :=
  ⟨h.coefficients,h.remainder⟩

theorem transport_nonfree (h : T.TraceTest) : (transport T).TraceTest :=
  ⟨h.centered,h.amplitudePositive,h.shortDistance,h.excludes⟩


/-- Every surviving order has at least three slots. All its active
anchors admit spatial rotations, including the scalar trace. -/
def Remaining (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ) :=
  ∀ d, 3 ≤ d → ∀ a : Letters d, ∀ t : WilsonFamily.SeparatedTest d,
    (∀ i, promote (a i) ≠ traceLetter) →
    Candidate (promote ∘ a) t → Pinned g slope m o a t →
    ¬ LocalPieces g slope a t →
    WordBudget.ScalarTails g slope m o a t ∧ WordBudget.GroupedBands g slope m o a t

theorem converge (hg : g.IsSimple) (hs : 0 < slope)
    (control : Remaining g slope m o) :
    (meshModel g slope m hm).Converges o
      (fun v => Wordwise.extend (centeredAnswers S.answers) v) := by
  intro n v t
  by_cases low : n ≤ 2
  · exact low_convergence S low v t
  have limit : ReadLimit g slope m o (center ∘ v)
      (Wordwise.extend S.answers (center ∘ v)) t := by
    by_contra miss
    obtain ⟨a,nz,noise,vis,can,_⟩ := coefficient_loss hg hs hm S.order S.recover miss
    have lose := (lose_iff hm (Nat.zero_lt_of_lt (lt_of_not_ge low))).mpr vis
    have pin := pin_loss hg hs hm S.order lose
    obtain ⟨tail,bands⟩ := control n (lt_of_not_ge low) a t
      (safe_support v a nz) can pin (fun loc => lose (pieces_tight hg hs hm S.order loc))
    exact noise (WordBudget.quiet_from_bands hm S.order tail bands)
  rw [show Wordwise.extend S.answers (center ∘ v) =
    Wordwise.extend (centeredAnswers S.answers) v from funext (extend_center _ _)] at limit
  exact limit.2

theorem finish (hg : g.IsSimple) (hs : 0 < slope)
    (control : Remaining g slope m o) {c : ℝ} (cal : S.Calibrated c)
    (recon : T.Reconstructed) (phase : PhaseEstimates T)
    (ident : Identifies T (centeredAnswers S.answers) S.spectrum c) :
    (transport T).Properties o := by
  refine ⟨?_,transport_reconstruction recon,transport_ope (CloverNative.Assembly.expansion T recon phase),
    transport_nonfree (nonfree hg S.pair.spectral recon ident cal.2)⟩
  intro n v t
  obtain ⟨fit,row,mesh,vol⟩ := converge S hg hs control n v t
  refine ⟨fit,row,mesh,?_⟩
  have eq : (∫ x, t x * T.correlation none (T.project ∘ v) x) =
      ∫ x, t x * Wordwise.extend (centeredAnswers S.answers) v x := by
    apply integral_congr_ae
    filter_upwards [ident.mixture n v] with x h
    by_cases z : t x = 0
    · simp only [z,zero_mul]
    have sep := t.tsupport_subset (subset_tsupport _ z)
    rw [← recon.mixture (T.project ∘ v) x sep,h sep]
  rw [← eq] at vol
  exact vol


open Repoint CrossTime

/-- One mesh for all increasing volume orders. The same rows carry
the translated sector, the axial spectrum and every two-point test. -/
theorem selection_two (hg : g.IsSimple) (hs : 0 < slope)
    (A : History.Family g slope) (W : Recut.Tables) :
    ∃ m : ℕ → ℕ, ∃ hm : StrictMono m, ∃ F : ℕ → ℝ → ℝ,
      ∃ row base : ℕ → History.Law, ∃ rows : Bands.Rows,
      WilsonRegularity (meshModel g slope m hm) ∧ Mesh g slope m F ∧
      ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧
        ∃ S : Row g slope m (p ∘ q) hm F,
        ∃ K : Record (allWords (grid g slope) A) W S row base rows,
        ∃ B : Action (grid g slope) A K, Nonempty (Translation B) ∧
        ∀ n ≤ 2, ∀ v : Fin n → Token, ∀ t : WilsonFamily.SeparatedTest n,
          (∀ᶠ l in atTop, (meshModel g slope m hm).suitable (p (q l)) t) ∧
          ∃ z : ℕ → ℂ, (∀ r, (meshModel g slope m hm).suitable r t →
            Tendsto (fun j => (meshModel g slope m hm).smear j r v t) atTop (𝓝 (z r))) ∧
            Tendsto (fun l => z (p (q l))) atTop
              (𝓝 (∫ x, t x * Wordwise.extend (centeredAnswers S.answers) v x)) := by
  obtain ⟨m,hm,F,row,base,rows,_,mesh,pick⟩ := translated_selection hg hs A W
  refine ⟨m,hm,F,row,base,rows,regular_mesh g hs hm,mesh,fun p hp => ?_⟩
  obtain ⟨q,hq,S,K,B,Q,_⟩ := pick p hp
  exact ⟨q,hq,S,K,B,⟨Q⟩,fun n le v t => low_convergence S le v t⟩

/-- The remaining hypotheses are on the very same translated record.
The normalization here is evaluated before the spacetime identification. -/
theorem joint
    (data : ∀ g : GaugeGroup, g.IsSimple → ∃ slope : ℝ, 0 < slope ∧
      ∃ A : History.Family g slope, ∃ W : Recut.Tables,
      ∀ {m o : ℕ → ℕ} {hm : StrictMono m} {F : ℕ → ℝ → ℝ}
        {S : Row g slope m o hm F} {row base : ℕ → History.Law} {rows : Bands.Rows}
        (K : Record (allWords (grid g slope) A) W S row base rows)
        (B : Action (grid g slope) A K) (_ : Translation B),
        Remaining g slope m o ∧ CauchySeq (relativeReserve K.law) ∧
        ∀ r ≥ (1:ℝ), Tendsto (relativeReserve K.law) atTop (𝓝 r) →
          ∃ T : Hierarchy (model g slope m hm), T.Reconstructed ∧ PhaseEstimates T ∧
            Identifies T (centeredAnswers S.answers) S.spectrum (Real.sqrt (target g * r))) :
    JointExistence := by
  intro g hg
  obtain ⟨s,hs,A,W,inputs⟩ := data g hg
  obtain ⟨m,hm,F,row,base,rows,reg,_,pick⟩ := selection_two hg hs A W
  refine ⟨_,reg,fun p hp => ?_⟩
  obtain ⟨q,hq,S,K,B,⟨Q⟩,_⟩ := pick p hp
  obtain ⟨control,stable,build⟩ := inputs K B Q
  obtain ⟨r,floor,lim,_,cal⟩ := finite_reserve K hg hs stable
  obtain ⟨T,recon,phase,ident⟩ := build r floor lim
  exact ⟨q,hq,transport T,finish S hg hs control cal recon phase ident⟩

end
end NativePisotInterface.Singular.Past.Wilson.Orbit
#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.regular_mesh
#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.trace_at
#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.axial_exact
#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.extend_center
#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.low_convergence
#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.transport_reconstruction
#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.transport_ope
#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.transport_nonfree
#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.converge
#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.finish
#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.selection_two
#print axioms NativePisotInterface.Singular.Past.Wilson.Orbit.joint
