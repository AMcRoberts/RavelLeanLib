import research.CausalCylinderAxisTies

namespace NativePisotInterface.Singular.Past.Wilson.Orbit
open MeasureTheory Filter Topology YangMills Foundations.Substitutions.WilsonTick
open CloverNative Bands Bands.Wordwise CloverNative.Assembly
open CloverNative.Recut (half)
open scoped Classical
noncomputable section
namespace Branch
open Finset
variable {g : GaugeGroup} {slope : ℝ} {N p P k d K r s q : ℕ} {m o : ℕ → ℕ}
  {v : Letters (k+1)} {t : WilsonFamily.SeparatedTest (k+1)}
  {F : Filter (ℕ × ℕ)} {u : Points (k+1)} {a b ε δ : ℝ}

theorem local_piece {U : Set (Points (k+1))}
    (ep : 0 < ε) (dp : 0 < δ)
    (tiny : ∀ x, ‖Recut.testWeights g slope t N p x‖ ≤ δ/2)
    (high : 2*ε/δ ≤ K) (bad : ε < onSet g slope v t U K N p) :
    ∃ R : Finset (Sites g slope N p (k+1)),
      (∀ z ∈ R, (K:ℝ) < ‖entry g slope v N p z‖ ∧
        locate (family g slope) N p z ∈ U ∧ Recut.testWeights g slope t N p z ≠ 0) ∧
      (∑ z ∈ R, ‖Recut.testWeights g slope t N p z‖) ≤ δ ∧
      ε/4 < ‖∑ z ∈ R, contribution g slope v t N p z‖ := by
  let R := univ.filter fun z : Sites g slope N p (k+1) =>
    (K:ℝ) < ‖entry g slope v N p z‖ ∧
      locate (family g slope) N p z ∈ U ∧ Recut.testWeights g slope t N p z ≠ 0
  have eq : onSet g slope v t U K N p = ∑ z ∈ R, ‖contribution g slope v t N p z‖ := by
    unfold R
    rw [onSet,sum_filter]
    apply sum_congr rfl
    intro z _
    by_cases h : Recut.testWeights g slope t N p z = 0
    · simp [contribution,h]
    simp [h]
  rw [eq] at bad
  have cost (z) (hz : z ∈ R) : 2*ε/δ * ‖Recut.testWeights g slope t N p z‖ ≤
      ‖contribution g slope v t N p z‖ := by
    rw [contribution,norm_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (high.trans (mem_filter.mp hz).2.1.le) (norm_nonneg _)
  obtain ⟨T,sub,sz,pay⟩ := small_piece R _ _ ep dp (fun _ => norm_nonneg _) tiny cost bad
  exact ⟨T,fun _ h => (mem_filter.mp (sub h)).2,sz,pay⟩

theorem aligned_faces {R : Finset (Sites g slope N p (k+1))}
    {y : Sites g slope N p (spectators v)}
    (same : ∀ z ∈ R, faceSites v z = y) {z} (hz : z ∈ R)
    {I : Finset (Fin (k+1))} (faces : ∀ i ∈ I, v i ≠ none) :
    Aligned I z R ∧ (I.Nonempty → Independent R) := by
  have agree (w) (hw : w ∈ R) (i) (hi : i ∈ I) : w i = z i := by
    have e := congrFun ((same w hw).trans (same z hz).symm)
      ((Fintype.equivFin (Faces v)) ⟨i,faces i hi⟩)
    simpa only [faceSites,Equiv.symm_apply_apply] using e
  refine ⟨fun w hw i hi j hj => by rw [agree w hw i hi,agree w hw j hj],?_⟩
  rintro ⟨i,hi⟩ w hw w' hw' shift e
  have eq : w' i + shift = w' i + 0 := by
    rw [← e i,add_zero,agree w hw i hi,agree w' hw' i hi]
  have zero := add_left_cancel eq
  exact funext fun j => by rw [e j,zero,add_zero]

theorem family_peel {R : Finset (Sites g slope N p (k+1))}
    {y : Sites g slope N p (spectators v)}
    (same : ∀ z ∈ R, faceSites v z = y) {z} (hz : z ∈ R)
    {I : Finset (Fin (k+1))} (faces : ∀ i ∈ I, v i ≠ none)
    {l : Axis} (small : Narrow p u l I) (size : r < I.card)
    (near : Nearby p u (locate (family g slope) N p z))
    (pres : Preserves u z a) (ready : OrderedSplit v g slope N p a q)
    (live : Live v (nextLevel^[r] K) R) :
    ∃ Y : Finset (Sites g slope N p (k+1)), Independent Y ∧ Live v K Y ∧
      R.card * q^r ≤ Y.card := by
  have gap := narrow_short l small
    (fun i hi j hj lt => near i j l lt (small.2 i hi j hj)) pres
  obtain ⟨al,sep⟩ := aligned_faces same hz faces
  obtain ⟨Y,ind,live',_,count⟩ := peel_all (P₀ := fun _ => True)
    (fun _ _ _ _ => trivial) (fun _ _ => trivial) ready r size gap al
    (sep (card_pos.mp (Nat.zero_le r |>.trans_lt size))) live
  exact ⟨Y,ind,live',count⟩

#print axioms local_piece
#print axioms family_peel

/-- The signed row and every expansion below are on one lattice. -/
def gathered (g : GaugeGroup) (slope : ℝ) (v : Letters (k+1))
    (t : WilsonFamily.SeparatedTest (k+1)) (u : Points (k+1)) (U : Set (Points (k+1)))
    (b B ε δ : ℝ) (K M N p : ℕ) :=
  ∃ R : Finset (Sites g slope N p (k+1)), ∃ y : Sites g slope N p (spectators v),
    ∃ q : ℕ, b*((N:ℝ)+2) ≤ bits N^3 * q ∧ M < R.card ∧
    ε * thermalPower slope N v < R.card * (rowVolume p v * B) ∧
    (∑ z ∈ R, ‖Recut.testWeights g slope t N p z‖) ≤ δ ∧
    ε < rowCount g slope v N p * ‖∑ z ∈ R, contribution g slope v t N p z‖ ∧
    (∀ z ∈ R, faceSites v z = y ∧ locate (family g slope) N p z ∈ U ∧
      Recut.testWeights g slope t N p z ≠ 0) ∧
    ∀ r ≤ 4*k, Live v (nextLevel^[r] K) R ∧
      (CutPlan p u univ r → ∀ z ∈ R, Expansion v z univ r q) ∧
      ∀ l I, Narrow p u l I → (∀ i ∈ I, v i ≠ none) → r < I.card →
        ∃ Y : Finset (Sites g slope N p (k+1)), Independent Y ∧ Live v K Y ∧ R.card * q^r ≤ Y.card

def coupled (g : GaugeGroup) (slope : ℝ) (v : Letters (k+1))
    (t : WilsonFamily.SeparatedTest (k+1)) (u : Points (k+1)) (F : Filter (ℕ × ℕ)) :=
  ∃ b > (0:ℝ), ∃ B > (0:ℝ), ∀ U ∈ 𝓝 u, ∃ ε > (0:ℝ), ∀ δ > (0:ℝ), ∀ K M : ℕ,
    ∃ᶠ e : ℕ × ℕ in F, gathered g slope v t u U b B ε δ K M e.1 e.2

theorem gather (hg : g.IsSimple) (hs : 0 < slope) (can : Canonical v)
    (mark : ∃ i, v i = none) (box : (family g slope).suitable p t) (mem : u ∈ tsupport t)
    (persist : PersistentAt g slope v t F u)
    (later : ∀ᶠ e in F, p ≤ e.2 ∧ (p = e.2 ∨ fitsAxes p u))
    (order : ∀ J : ℕ → ℕ → Prop, (∀ p, ∀ᶠ N in atTop, J N p) → ∀ᶠ e in F, J e.1 e.2) :
    coupled g slope v t u F := by
  have fit := (box_iff g slope t p).mp box
  obtain ⟨a,ap,near⟩ := near_width (x := u) (p := p) (fit u mem)
  obtain ⟨b,bp,ready⟩ := branching_factor hg hs can ap
  obtain ⟨B,Bp,charge⟩ := row_charge hg hs can t
  refine ⟨b,bp,B,Bp,?_⟩
  intro U hu
  obtain ⟨ε,ep,bad⟩ := persist _ (inter_mem hu (near.and (near_order p u)))
  have pos : (0:ℝ) < ε/4 := by positivity
  refine ⟨ε/4,pos,?_⟩
  intro δ dp K M
  let L := (range (4*k+1)).sup fun r => nextLevel^[r] K
  obtain ⟨J,loss,late,high⟩ := (bad.and_eventually ((eventually_ge_atTop L).and
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop (2*ε/δ)))).exists
  have tiny := atoms g slope (Nat.succ_pos k) t dp
  have mince := order (fun N P => ∀ z, ‖Recut.testWeights g slope t N P z‖ ≤ δ/2)
    (fun P => tiny.mono fun _ h => h P)
  have cost := order (fun N P => ∀ R : Finset (Sites g slope N P (k+1)),
    ∀ ε : ℝ, ε < rowCount g slope v N P * ‖∑ z ∈ R, contribution g slope v t N P z‖ →
    ε * thermalPower slope N v < R.card * (rowVolume P v * B))
    (fun P => charge.mono fun _ h => h P)
  have select := order _ (fun P => shared_fiber hg hs can mark t P M pos)
  refine (loss.and_eventually (later.and ((order _ ready).and (mince.and
    (cost.and select))))).mono ?_
  rintro ⟨N,P⟩ ⟨too,⟨le,mode⟩,⟨q,low,split⟩,little,price,pick⟩
  obtain ⟨T,rows,light,pay⟩ := local_piece ep dp little high too
  obtain ⟨y,many,signal⟩ := pick T pay
  let R := T.filter fun z => faceSites v z = y
  have sub : R ⊆ T := filter_subset _ _
  have same : ∀ z ∈ R, faceSites v z = y := fun _ h => (mem_filter.mp h).2
  refine ⟨R,y,q,low,many,price R _ signal,
    (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => norm_nonneg _)).trans light,
    signal,fun z h => ⟨same z h,(rows z (sub h)).2.1.1,(rows z (sub h)).2.2⟩,?_⟩
  have point (z) (h : z ∈ R) : Function.Injective z ∧ Preserves u z a ∧
      Nearby P u (locate (family g slope) N P z) := by
    obtain ⟨_,⟨_,gap,ord⟩,nz⟩ := rows z (sub h)
    have test := subset_tsupport t (show t (locate (family g slope) N P z) ≠ 0 from
      fun zero => nz (mul_eq_zero_of_right _ zero))
    refine ⟨fun i j eq => t.tsupport_subset test
      (congrArg ((family g slope).place N P) eq),preserves_of_width ?_,?_⟩
    · exact fun i j l ne => (gap i j l ne).trans (wider le (fit _ test) i j l)
    intro i j l lt short
    have narrow : u i l-u j l < (p:ℝ)+1 := by
      rcases mode with eq|room
      · rwa [show p = P from eq]
      exact room l i j
    have step := ord i j l lt narrow
    exact ⟨step.1,step.2.trans_le (add_le_add_left (Nat.cast_le.mpr le) _)⟩
  intro r hr
  have cutoff : nextLevel^[r] K ≤ J :=
    (le_sup (f := fun r => nextLevel^[r] K) (mem_range.mpr (Nat.lt_succ_of_le hr))).trans late
  have live : Live v (nextLevel^[r] K) R := fun z h =>
    ⟨(point z h).1,lt_of_le_of_lt (Nat.cast_le.mpr cutoff) (rows z (sub h)).1⟩
  refine ⟨live,fun plan z hz => realize_cut plan (point z hz).2.1 (point z hz).2.2 split,?_⟩
  intro l I narrow faces width
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < R.card from (Nat.zero_le M).trans_lt many)
  exact family_peel same hz faces narrow width (point z hz).2.2 (point z hz).2.1 split live

#print axioms gather

def faceLevel (p : ℕ) (u : Points (k+1)) (v : Letters (k+1)) (r : ℕ) :=
  ∃ l I, Narrow p u l I ∧ (∀ i ∈ I, v i ≠ none) ∧ r < I.card

theorem face_growth (hs : 0 < slope) (data : coupled g slope v t u F)
    (faces : faceLevel p u v r) (large : ∀ᶠ e in F, p ≤ e.2) :
    ∀ K : ℕ, ∀ C : ℝ, ∃ᶠ e : ℕ × ℕ in F,
      C*((e.1:ℝ)+2)^r < bits e.1^(3*r) * (population g slope v K e.1 e.2).card := by
  obtain ⟨b,bp,B,_,all⟩ := data
  obtain ⟨ε,_,go⟩ := all Set.univ Filter.univ_mem
  obtain ⟨l,I,narrow,faces,size⟩ := faces
  have small : I.card ≤ k+1 := (card_le_card (subset_univ _)).trans_eq
    (card_univ.trans (Fintype.card_fin _))
  intro K C
  obtain ⟨M,high⟩ := exists_nat_gt (C / b^r)
  refine ((go 1 one_pos K M).and_eventually large).mono ?_
  rintro ⟨N,P⟩ ⟨⟨R,y,q,low,many,_,_,_,_,family⟩,le⟩
  have fits : Narrow P u l I :=
    ⟨narrow.1,fun i hi j hj => (narrow.2 i hi j hj).trans_le (add_le_add_left
      (Nat.cast_le.mpr le) _)⟩
  obtain ⟨Y,sep,live,cap⟩ := (family r (by omega)).2.2 l I fits faces size
  have count := cap.trans (population_size hs sep live)
  have big := (div_lt_iff₀ (pow_pos bp r)).mp
    (high.trans (Nat.cast_lt.mpr many))
  change C*((N:ℝ)+2)^r < bits N^(3*r) * (population g slope v K N P).card
  calc
    _ < ((R.card:ℝ) * b^r)*((N:ℝ)+2)^r := mul_lt_mul_of_pos_right big (by positivity)
    _ = (R.card:ℝ)*(b*((N:ℝ)+2))^r := by rw [mul_pow,mul_assoc]
    _ ≤ (R.card:ℝ)*(bits N^3*q)^r := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg bp.le (by positivity)) low r) (Nat.cast_nonneg _)
    _ = bits N^(3*r)*((↑(R.card*q^r:ℕ)):ℝ) := by
      rw [mul_pow,pow_mul,Nat.cast_mul,Nat.cast_pow,mul_left_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr count) (by unfold bits; positivity)

def jointRows (g : GaugeGroup) (slope : ℝ) (m o : ℕ → ℕ)
    (v : Letters (k+1)) (t : WilsonFamily.SeparatedTest (k+1)) :=
  ∃ x ∈ tsupport t, Function.Injective x.ofLp ∧
    ((∃ p, (family g slope).suitable p t ∧ PersistentAt g slope v t (fixedOrder m p) x ∧
      (∀ i, SingleScale (promote ∘ v) i → ¬ FitsCut (promote ∘ v) i p x) ∧
      coupled g slope v t x (fixedOrder m p)) ∨
    (PersistentAt g slope v t (volumeOrder m o) x ∧
      (∀ P, Roomy P t → ∀ i, SingleScale (promote ∘ v) i → ¬ FitsCut (promote ∘ v) i P x) ∧
      coupled g slope v t x (volumeOrder m o)))

theorem active_joint (hg : g.IsSimple) (hs : 0 < slope) (hm : StrictMono m)
    (ho : StrictMono o) (h : Active g slope m o v t) : jointRows g slope m o v t := by
  obtain ⟨x,hx,inj,which⟩ := h.2.2.2.1
  refine ⟨x,hx,inj,?_⟩
  rcases which with ⟨p,fit,live,blocked⟩|⟨live,blocked⟩
  · refine Or.inl ⟨p,fit,live,blocked,?_⟩
    apply gather hg hs h.2.1 h.2.2.1 fit hx live
    · rw [fixedOrder,eventually_map]
      exact Eventually.of_forall fun _ => ⟨le_rfl,Or.inl rfl⟩
    intro J go
    rw [fixedOrder,eventually_map]
    exact hm.tendsto_atTop.eventually (go p)
  obtain ⟨p,room⟩ := roomy_exists t
  refine Or.inr ⟨live,blocked,?_⟩
  apply gather hg hs h.2.1 h.2.2.1 (roomy_fit g slope room) hx live
  · rw [volumeOrder,eventually_map,eventually_curry_iff]
    filter_upwards [ho.tendsto_atTop.eventually_ge_atTop p] with j hj
    exact Eventually.of_forall fun _ => ⟨hj,Or.inr (roomy_axes room hx)⟩
  intro J go
  rw [volumeOrder,eventually_map,eventually_curry_iff]
  exact Eventually.of_forall fun j => hm.tendsto_atTop.eventually (go (o j))

#print axioms face_growth
#print axioms active_joint

end Branch
end
end NativePisotInterface.Singular.Past.Wilson.Orbit
