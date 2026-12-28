import research.CausalCylinderLocalHull
namespace NativePisotInterface.Singular.Past.Wilson.SpaceTime.LocalHull
open MeasureTheory Filter Topology YangMills Foundations.Substitutions.WilsonTick
open CloverNative CloverNative.Assembly Repoint CrossTime
open CloverSplit (nested nested_mesh nested_volume)
open scoped Classical InnerProductSpace
noncomputable section
variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ}

theorem coord_limit (g : GaugeGroup) (slope : ℝ) (hm : StrictMono m) (ho : StrictMono o)
    (z : ℕ → ℤ) {x : ℝ} (lim : Tendsto (fun N => (z N:ℝ)/((N:ℝ)+2)) atTop (𝓝 x)) :
    Tendsto (fun a : ℕ × ℕ => (((m a.2+2:ℕ):ℝ))⁻¹ *
      (((z (m a.2) : ZMod (ravelLattice g slope (m a.2) (o a.1)).val).valMinAbs):ℝ))
      CloverSplit.nested (𝓝 x) := by
  have mesh := hm.tendsto_atTop.comp nested_mesh
  have vol := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (ho.tendsto_atTop.comp nested_volume)
  refine (lim.comp mesh).congr' ?_
  filter_upwards [(lim.abs.comp mesh).eventually (gt_mem_nhds (lt_add_one |x|)),
    vol.eventually_ge_atTop (|x|+1)] with a small large
  let N := m a.2
  let p := o a.1
  let l := ravelLattice g slope N p
  have size : |(z N:ℝ)/((N:ℝ)+2)| < (p:ℝ)+1 :=
    (lt_of_lt_of_le small large).trans (lt_add_one _)
  rw [abs_div,abs_of_pos (show 0 < (N:ℝ)+2 by positivity)] at size
  have bound := (div_lt_iff₀ (by positivity : 0 < (N:ℝ)+2)).mp size
  have both : |(z N:ℝ)*2| < (l.val:ℝ) := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),show l.val = _ from ravel_lattice_even slope N p]
    push_cast
    exact (mul_lt_mul_of_pos_right bound zero_lt_two).trans_eq (by ring)
  have bi : |z N * 2| < (l.val:ℤ) := by exact_mod_cast both
  have eq := (ZMod.valMinAbs_spec ((z N):ZMod l.val) (z N)).mpr
    ⟨rfl,(abs_lt.mp bi).1,(abs_lt.mp bi).2.le⟩
  change (z N:ℝ)/((N:ℝ)+2) = (((N+2:ℕ):ℝ))⁻¹ * (((z N:ZMod l.val).valMinAbs):ℝ)
  rw [eq,div_eq_inv_mul,Nat.cast_add,Nat.cast_ofNat]

def scheduled (b : Origin g slope) (i : ℕ) := Repoint.shift b (axisTrack g slope (times i))

section Schedule
variable {Γ : Type} [AddGroup Γ] {D : Charts g slope Γ} {A : History.Family g slope}
  {hm : StrictMono m} {F : ℕ → ℝ → ℝ}
  {S : Row g slope m o hm F} {W : Recut.Tables}
  {row base : ℕ → History.Law} {rows : Bands.Rows}
  {C : Record (allWords D A) W S row base rows}

def scheduleIndex (D : Charts g slope Γ) (a : Γ) (i : ℕ) :=
  rebase D a (root D (2*i))

theorem scheduleIndex_track (D : Charts g slope Γ) (A : History.Family g slope) (a : Γ) (i : ℕ) :
    Assembly.mixed probes (Assembly.mixed integers (allWords D A)) (Repoint.slot (scheduleIndex D a i)) =
      Repoint.shift (D.frame a) (axisTrack g slope (times i)) := by
  unfold scheduleIndex Repoint.slot allWords
  rw [odd,odd,orbit_rebase,original_at,even]

theorem translated_state (hs : 0 < slope) (P : Action D A C) (a : Γ) (i : ℕ) :
    (atOrigin P a (states P.E.cut i) : Assembly.Space C.law) =
      coordinate C.law (Repoint.slot (scheduleIndex D a i)+1) := by
  let B := Assembly.mixed probes (Assembly.mixed integers (allWords D A))
  let k := root D (2*i)
  have l : B (Assembly.slot i) = axisTrack g slope (times i) := slot_eq _ _
  have r : B (Repoint.slot k) = axisTrack g slope (times i) := by
    unfold B Repoint.slot k allWords
    rw [odd,odd,original_at,even]
  have base : embed_time D A C P.E (states P.E.cut i) =
      (((Real.sqrt (Repoint.margin C.law k))⁻¹ : ℝ) : ℂ) • gen C.law k := by
    apply Subtype.ext
    change P.E.U (states P.E.cut i) = _ • unit C.law k
    rw [P.E.realizes,same_track C.built (l.trans r.symm)
      (by change (B (Assembly.slot i)).arity = 1; rw [l]),decode_gen]
  change ((P.V a (embed_time D A C P.E (states P.E.cut i))) : Assembly.Space C.law) = _
  rw [base,map_smul,P.move,decode_gen]
  unfold scheduleIndex
  rw [margin_invariant D (Assembly.mixed times A) C hs]
  rfl

theorem scheduled_limit (hs : 0 < slope) (P : Action D A C) (a b : Γ) (i j : ℕ) :
    Tendsto (fun z : ℕ × ℕ =>
      Repoint.cross (scheduled (D.frame a) i) (scheduled (D.frame b) j) (m z.2) (o z.1))
      CloverSplit.nested (𝓝 ⟪atOrigin P a (states P.E.cut i),atOrigin P b (states P.E.cut j)⟫_ℂ) := by
  have single (a : Γ) (i) :
      (Assembly.mixed probes (Assembly.mixed integers (allWords D A)) (Repoint.slot (scheduleIndex D a i))).arity = 1 := by
    rw [scheduleIndex_track]; rfl
  have lim := C.built.recoverable _ _ (C.built.singles _ (single a i)) (C.built.singles _ (single b j))
  rw [← History.decode_eq] at lim
  have e := translated_state hs P
  change Tendsto _ _ (𝓝 ⟪(atOrigin P a (states P.E.cut i) : Assembly.Space C.law),
    (atOrigin P b (states P.E.cut j) : Assembly.Space C.law)⟫_ℂ)
  rw [e,e,coordinate_inner]
  refine lim.congr fun z => ?_
  unfold History.readWord
  rw [scheduleIndex_track,scheduleIndex_track]
  rfl

end Schedule

def timeTick (i N : ℕ) : ℤ := (oddAddress N (times i).val:ℤ) + 1

theorem tick_limit (i : ℕ) :
    Tendsto (fun N : ℕ => (timeTick i N : ℝ)/((N:ℝ)+2)) atTop (𝓝 (times i).val) := by
  have lim : Tendsto (fun N : ℕ => (oddAddress N (times i).val:ℝ)/((N:ℝ)+2))
      atTop (𝓝 (times i).val) := oddScale_tendsto (times i).property.le
  have inv := (tendsto_atTop_add_const_right atTop 2
    (tendsto_natCast_atTop_atTop (R := ℝ))).inv_tendsto_atTop
  have h := lim.add inv
  rw [add_zero] at h
  exact h.congr fun n => by simp [timeTick,add_div]

def sitesAt (g : GaugeGroup) (slope : ℝ) (a b : Moves) (i j N p : ℕ) : Pairs g slope N p :=
  CloverNative.join (n := 1) (k := 1)
    (CloverNative.advance ((scheduled ((grid g slope).frame a) i).sites N p) 1)
    ((scheduled ((grid g slope).frame b) j).sites N p)

theorem first (g : GaugeGroup) (slope : ℝ) (a b : Moves) (i j N p : ℕ) :
    sitesAt g slope a b i j N p 0 =
      tsite _ (oddAddress N (times i).val) + ((grid g slope).frame a).site N p + tsite _ 1 := by
  change CloverNative.advance ((scheduled ((grid g slope).frame a) i).sites N p) 1 (0:Fin 1) = _
  unfold scheduled
  simp only [CloverNative.advance,sites,probe_site]

theorem second (g : GaugeGroup) (slope : ℝ) (a b : Moves) (i j N p : ℕ) :
    sitesAt g slope a b i j N p 1 =
      reflSite (tsite _ (oddAddress N (times j).val) + ((grid g slope).frame b).site N p) := by
  change reflSite ((scheduled ((grid g slope).frame b) j).sites N p (0:Fin 1)) = _
  unfold scheduled
  simp only [sites,probe_site]

def positions (a b : Moves) (i j : ℕ) : Points 2 :=
  WithLp.toLp 2 ![event a (times i).val,event b (-(times j).val)]


def signedTick (a b : Moves) (i j : ℕ) (k : Fin 2) (d : Axis) (N : ℕ) : ℤ :=
  if k = 0 then Fin.snoc (α := fun _ => ℤ) (fun h => ticksAt N h a) (timeTick i N) d
  else Fin.snoc (α := fun _ => ℤ) (fun h => ticksAt N h b) (-timeTick j N) d

theorem site_tick (g : GaugeGroup) (slope : ℝ) (a b : Moves) (i j N p : ℕ)
    (k : Fin 2) (d : Axis) :
    sitesAt g slope a b i j N p k d =
      (signedTick a b i j k d N : ZMod (ravelLattice g slope N p).val) := by
  fin_cases k
  · change sitesAt g slope a b i j N p 0 d = (signedTick a b i j 0 d N : ZMod _)
    rw [first,signedTick,if_pos rfl]
    refine Fin.lastCases ?_ (fun h => ?_) d
    · rw [Fin.snoc_last,Pi.add_apply,Pi.add_apply]
      rw [show Fin.last 3 = timeAxis from rfl,Origin.spatial,add_zero]
      simp only [tsite,Pi.single_eq_same,timeTick,Int.cast_add,Int.cast_natCast,Int.cast_one,Nat.cast_one]
    rw [Fin.snoc_castSucc,Pi.add_apply,Pi.add_apply,grid_lift]
    simp only [tsite,Pi.single_eq_of_ne (show h.castSucc ≠ timeAxis from Fin.castSucc_ne_last h),zero_add,add_zero]
  change sitesAt g slope a b i j N p 1 d = (signedTick a b i j 1 d N : ZMod _)
  rw [second,signedTick,if_neg (by decide : (1 : Fin 2) ≠ 0)]
  refine Fin.lastCases ?_ (fun h => ?_) d
  · rw [Fin.snoc_last,reflSite_time,Pi.add_apply]
    simp only [Origin.spatial,add_zero,tsite,Pi.single_eq_same,timeTick,Int.cast_neg,Int.cast_add,
      Int.cast_one,Int.cast_natCast]
    ring
  rw [Fin.snoc_castSucc,reflSite_space _ (Fin.castSucc_ne_last h),Pi.add_apply,grid_lift]
  simp only [tsite,Pi.single_eq_of_ne (show h.castSucc ≠ timeAxis from Fin.castSucc_ne_last h),zero_add]

theorem signed_limit (a b : Moves) (i j : ℕ) (k : Fin 2) (d : Axis) :
    Tendsto (fun N => (signedTick a b i j k d N : ℝ)/((N:ℝ)+2)) atTop (𝓝 (positions a b i j k d)) := by
  fin_cases k
  · change Tendsto (fun N => (signedTick a b i j 0 d N : ℝ)/((N:ℝ)+2)) atTop
      (𝓝 (event a (times i).val d))
    refine Fin.lastCases ?_ (fun h => ?_) d <;>
      simp only [signedTick,if_true,event,Fin.snoc_last,Fin.snoc_castSucc]
    · exact tick_limit i
    exact displacement_limit h a
  change Tendsto (fun N => (signedTick a b i j 1 d N : ℝ)/((N:ℝ)+2)) atTop
    (𝓝 (event b (-(times j).val) d))
  refine Fin.lastCases ?_ (fun h => ?_) d <;>
    simp only [signedTick,if_neg (by decide : (1:Fin 2) ≠ 0),event,Fin.snoc_last,Fin.snoc_castSucc]
  · simp only [Int.cast_neg,neg_div]
    exact (tick_limit j).neg
  exact displacement_limit h b

theorem location (g : GaugeGroup) (slope : ℝ) (hm : StrictMono m) (ho : StrictMono o)
    (a b : Moves) (i j : ℕ) :
    Tendsto (fun z : ℕ × ℕ => whereAt g slope (m z.2) (o z.1)
      (sitesAt g slope a b i j (m z.2) (o z.1))) CloverSplit.nested (𝓝 (positions a b i j)) := by
  apply (PiLp.continuous_toLp 2 _).continuousAt.tendsto.comp
  apply tendsto_pi_nhds.mpr
  intro k
  apply (PiLp.continuous_toLp 2 _).continuousAt.tendsto.comp
  apply tendsto_pi_nhds.mpr
  intro d
  refine (coord_limit g slope hm ho _ (signed_limit a b i j k d)).congr fun z => ?_
  rw [← site_tick]
  rfl


theorem nearby (a b : Moves) (i j : ℕ) :
    Tendsto (fun d => positions a (b+d) i j) near (𝓝 (positions a b i j)) := by
  have shift : Tendsto (fun d => event d 0) near (𝓝 0) := by
    have h : Tendsto place near (𝓝 0) := tendsto_comap
    rw [← event_zero]
    apply (PiLp.continuous_toLp 2 _).continuousAt.tendsto.comp
    apply tendsto_pi_nhds.mpr
    intro k
    refine Fin.lastCases ?_ (fun l => ?_) k <;> simp only [ Fin.snoc_last,Fin.snoc_castSucc,map_zero]
    · exact tendsto_const_nhds
    exact tendsto_pi_nhds.mp h l
  have lim := shift.const_add (event b (-(times j).val))
  rw [add_zero] at lim
  apply (PiLp.continuous_toLp 2 _).continuousAt.tendsto.comp
  apply tendsto_pi_nhds.mpr
  intro k
  fin_cases k
  · exact tendsto_const_nhds
  refine lim.congr fun d => ?_
  change event b _ + event d 0 = event (b+d) _
  rw [← event_add,add_zero]

theorem generic_near {a b : Moves} {i j : ℕ} (h : genericPair (positions a b i j)) :
    ∀ᶠ d in near, genericPair (positions a (b+d) i j) := by
  unfold genericPair
  rw [eventually_all]
  intro k
  have c : Continuous (fun z : Points 2 => axisGap z k) := by unfold axisGap; fun_prop
  exact ((c.tendsto _).comp (nearby a b i j)).eventually (lt_mem_nhds (h k))

variable {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ} {S : Row g slope m o hm F} {A : History.Family g slope}
  {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
  {K : Record (allWords (grid g slope) A) W S row base rows}
  (B : Action (grid g slope) A K) (Q : Translation B) (hs : 0 < slope)

def placed (a : Moves) (i : ℕ) := includeAt B a (states B.E.cut i)

include hs in
theorem lattice {a b : Moves} {i j : ℕ} (h : genericPair (positions a b i j)) :
    ⟪placed B a i,placed B b j⟫_ℂ = S.kernel (positions a b i j) := by
  have lim : Tendsto (fun z : ℕ × ℕ => obs g slope (m z.2) (o z.1)
      (sitesAt g slope a b i j (m z.2) (o z.1))) CloverSplit.nested
      (𝓝 (S.kernel (positions a b i j))) := by
    apply Metric.tendsto_nhds.mpr
    intro ε ep
    obtain ⟨r,rp,near⟩ := S.pair.localRead.lattice _ h ε ep
    filter_upwards [near,(location g slope hm S.order a b i j).eventually
      (Metric.ball_mem_nhds _ rp)] with z hz mem
    exact hz _ mem
  exact tendsto_nhds_unique (scheduled_limit hs B a b i j) lim

def physical (a : Moves) (i : ℕ) :=
  Source.continuousPart (native B Q) (placed B a i)

include hs in
theorem projected {a b : Moves} {i j : ℕ} (h : genericPair (positions a b i j)) :
    ⟪physical B Q a i,physical B Q b j⟫_ℂ = S.kernel (positions a b i j) := by
  apply read_projection (native B Q) (Q.strong 0)
  have lim := S.pair.localRead.cont (x := positions a b i j) h
  have within : Tendsto (fun d => positions a (b+d) i j) near
      (𝓝[{x | genericPair x}] (positions a b i j)) :=
    tendsto_nhdsWithin_iff.mpr ⟨nearby a b i j,generic_near h⟩
  refine (lim.tendsto.comp within).congr' ?_
  filter_upwards [generic_near h] with d hd
  change S.kernel (positions a (b+d) i j) =
    ⟪placed B a i,Q.op d 0 (includeAt B b (states B.E.cut j))⟫_ℂ
  rw [Q.placed,RealTime.identity]
  exact (lattice B hs hd).symm

#print axioms location
#print axioms projected

end
end NativePisotInterface.Singular.Past.Wilson.SpaceTime.LocalHull

