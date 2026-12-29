import Foundations.Substitutions.Evolution.HistorySupport

/-! Receiver coordinates for finite observations of a decoded four-letter
history. The address scale and the number of local consumptions are
independent variables. -/
namespace Foundations.Logic.Survival.ExactWilson.Local
open Foundations.Substitutions.Evolution HistorySupport BoundaryClock CausalSectors
open LorentzChart PisotLorentz PisotSpec PisotSpec.Subst PisotSpec.NonunitReturnSeparation
open PisotSpec.AdelicSadic SadicGeomContext Filter Topology Matrix
open scoped Classical
noncomputable section

structure Observer (F : Family 4) where
  seq : ℕ → F.ι
  axis : Fin 4
  seed : Addr 4
  point : (canonicalCtx F).GroupSpace
  domain : Finset (Addr 4)
  convex : ConvexCut domain

variable {F : Family 4} (O : Observer F) (s : F.ι)

def frame (F : Family 4) (s : F.ι) := (strict_chart F s).choose

theorem frame_law :
    Function.Injective (frame F s) ∧
    (∀ x, time (frame F s x) = F.ell ⬝ᵥ x) ∧
    (∀ x, spatial (frame F s (proj (canonicalCtx F).u F.ell x)) = spatial (frame F s x)) ∧
    ∀ᶠ k in atTop, Causal (F.subst s) k (frame F s) ∧
      ∀ j, ‖spatial (frame F s (real (CausalSectors.jump (F.subst s) k j)))‖ <
        F.beta^k * F.ell j := (strict_chart F s).choose_spec

abbrev Receiver := Port O.domain F.ell
def event (k : ℕ) (a : Receiver O) : Event 3 :=
  position (F.subst s) F.beta k (frame F s) a

theorem local_tick (k : ℕ) (a : Receiver O) :
    time (event O s (k+1) a) = F.beta * time (event O s k a) := by
  rw [event,event,pos_time,pos_time,pow_succ',mul_assoc]

theorem endpoints (k : ℕ) (a : Receiver O) :
    let x := event O s k a.enter
    let y := event O s k a.consume
    spatial y = spatial x ∧
    time y - time x = F.beta^k * (date O.domain F.ell a.site -
      incoming O.domain F.ell a.prev a.site) ∧
    minkowskiSquare (y-x) = (time y - time x)^2 :=
  endpoint_clock a (F.subst s) F.beta k (frame F s)

theorem space_contracts (a : Receiver O) :
    Tendsto (fun k => spatial (event O s k a)) atTop (𝓝 0) := by
  let σ := F.subst s
  let G := canonicalCtx F
  let v := real a.site
  let z := proj G.u F.ell v
  have pol : IsPisotPoly σ.mat.charpoly F.beta := (F.same_mat s).symm ▸ F.pisot
  have det : σ.mat.det ≠ 0 := (F.same_mat s).symm ▸ F.nonsingular
  have left := length_left (d := 3) (F.lengths s)
  have hz : F.ell ⬝ᵥ z = 0 := psiR_proj G.u F.ell v G.huv
  have ne : F.ell ≠ 0 := fun h => ((F.lengths s).1 0).ne' (congrFun h 0)
  have decay := pisot_transverse_decay σ.mat F.beta pol det F.ell ne left z hz
  let S := spatialL.comp (frame F s)
  have cont : Continuous S := S.continuous_of_finiteDimensional
  have blind : S G.u = 0 := by
    have e := (frame_law s).2.2.1 G.u
    change spatial (frame F s (proj G.u F.ell G.u)) = spatial (frame F s G.u) at e
    have nz : psiR F.ell G.u ≠ 0 := G.huv
    rw [proj_u _ _ nz,map_zero] at e
    exact e.symm
  have right : realMat σ *ᵥ G.u = F.beta • G.u := by
    unfold realMat σ
    rw [F.same_mat]
    exact funext G.hu_right
  have lim := (cont.tendsto 0).comp decay
  rw [map_zero] at lim
  refine lim.congr fun k => ?_
  change S ((realMat σ ^ k) *ᵥ z) = spatial (event O s k a)
  unfold z proj
  rw [mulVec_sub,mulVec_smul,eigen_pow (d := 3) right,map_sub,map_smul,map_smul,
    blind,smul_zero,smul_zero,sub_zero,event,pos_space]
  have cast : real (chart σ k 0 a.site) = (realMat σ ^ k) *ᵥ v := by
    rw [chart,zero_add,realMat,← Matrix.map_pow]
    funext j
    exact RingHom.map_mulVec (Int.castRingHom ℝ) (σ.mat ^ k) a.site j
  rw [cast]
  rfl

def word := (canonicalCtx F).decode O.seq (by decide) O.axis rfl O.point
def site (r : ℕ) := HistorySupport.walk O.seed (word O).val r
def available (r : ℕ) := site O r ∈ O.domain ∧ site O (r+1) ∈ O.domain

def receive (r : ℕ) (h : available O r) : Receiver O :=
  let le := walk_mono O.seed (word O).val (Nat.le_succ r)
  ⟨r+1,site O r,site O (r+1),h.1,h.2,date O.domain F.ell (site O (r+1)),
    incoming_le O.convex h.1 h.2 le,le_rfl⟩

theorem receiver_support (r : ℕ) (h : available O r) :
    O.point ∈ support O.seq O.axis O.seed (receive O r h) := ⟨rfl,rfl⟩

def heard (k r : ℕ) (y : Event 3) : Prop :=
  ∃ h : available O r, y - event O s k (receive O r h) ∈ forwardCone

theorem at_receiver (k r : ℕ) (h : available O r) (p : Receiver O)
    (same : p.site = site O (r+1)) :
    heard O s k r (event O s k p) ↔ p.atTime = date O.domain F.ell p.site := by
  have beta := pow_pos (zero_lt_one.trans F.pisot.2.1) k
  have arrive (a : available O r) :
      event O s k p - event O s k (receive O r a) ∈ forwardCone ↔
      p.atTime = date O.domain F.ell p.site := by
    change ‖spatial _‖ ≤ time _ ↔ _
    rw [space_sub,time_sub,event,event,pos_space,pos_space,pos_time,pos_time]
    have e : (receive O r a).site = p.site := same.symm
    have d : (receive O r a).atTime = date O.domain F.ell p.site := by rw [same]; rfl
    rw [e,sub_self,norm_zero,d,sub_nonneg,mul_le_mul_iff_right₀ beta]
    exact ⟨fun le => le_antisymm p.pending le,fun eq => eq.ge⟩
  exact ⟨fun ⟨a,ok⟩ => (arrive a).mp ok, fun eq => ⟨h,(arrive h).mpr eq⟩⟩

theorem heard_mono (k r : ℕ) {y z : Event 3} (advance : z-y ∈ forwardCone)
    (prior : heard O s k r y) : heard O s k r z := by
  obtain ⟨h,inside⟩ := prior
  exact ⟨h,by rw [← sub_add_sub_cancel z y]; exact LorentzChart.add_mem advance inside⟩

theorem uniform_prefix :
    ∀ᶠ k in atTop, ∀ O : Observer F, ∀ a b : ℕ, ∀ _ha : available O a, ∀ hb : available O b, a ≤ b →
      heard O s k a (event O s k (receive O b hb)) := by
  filter_upwards [(frame_law s).2.2.2] with k hk
  intro O a b ha hb ab
  refine ⟨ha,?_⟩
  rcases ab.eq_or_lt with eq|lt
  · subst b
    rw [sub_self]
    exact LorentzChart.zero_mem
  let p := receive O a ha
  let q := receive O b hb
  have together : (support O.seq O.axis O.seed p ∩ support O.seq O.axis O.seed q).Nonempty :=
    ⟨O.point,receiver_support O a ha,receiver_support O b hb⟩
  have det : (F.subst s).mat.det ≠ 0 := (F.same_mat s).symm ▸ F.nonsingular
  have ord : p.r < q.r := Nat.succ_lt_succ lt
  obtain ⟨le,dt⟩ := common_order O.seq O.axis O.seed O.convex together ord.le
  obtain ⟨_,path⟩ := (chart_order (F.subst s) k det 0 p.site q.site).mpr le
  have cone := path_cone hk.1 path
  have clock (x : Addr 4) :
      time (frame F s (real (chart (F.subst s) k 0 x))) = F.beta^k * observedLength F.ell x := by
    rw [(frame_law s).2.1,chart,zero_add]
    exact ResetBranching.length_pow (F.lengths s) k x
  rw [real_sub,map_sub] at cone
  change ‖spatial _‖ ≤ time _ at cone
  rw [space_sub,time_sub,clock,clock,← mul_sub] at cone
  change ‖spatial (event O s k q - event O s k p)‖ ≤ time _
  rw [space_sub,time_sub,event,event,pos_space,pos_space,pos_time,pos_time,← mul_sub]
  exact cone.trans (mul_le_mul_of_nonneg_left (dt ord) (pow_nonneg (zero_lt_one.trans F.pisot.2.1).le _))

theorem causal_prefix :
    ∀ᶠ k in atTop, ∀ a b : ℕ, ∀ _ha : available O a, ∀ hb : available O b, a ≤ b →
      heard O s k a (event O s k (receive O b hb)) := by
  exact (uniform_prefix s).mono fun _ h => h O

#print axioms uniform_prefix
#print axioms causal_prefix
#print axioms frame_law
#print axioms local_tick
#print axioms endpoints
#print axioms space_contracts
#print axioms receiver_support
#print axioms at_receiver
end
end Foundations.Logic.Survival.ExactWilson.Local

namespace Foundations.Logic.Survival.ExactWilson.Local
open Foundations.Substitutions.Evolution HistorySupport BoundaryClock CausalSectors LorentzChart
open PisotSpec.AdelicSadic AncestryMemory
noncomputable section
variable {F : Family 4} (O : Observer F) (s : F.ι)

def arrived (k r : ℕ) (y : Event 3) : Prop :=
  ∃ h : available O r, y - event O s k (receive O r h).enter ∈ forwardCone

theorem arrival_at_entry (k r : ℕ) (h : available O r) :
    arrived O s k r (event O s k (receive O r h).enter) :=
  ⟨h,by rw [sub_self]; exact LorentzChart.zero_mem⟩

theorem heard_at_entry (k r : ℕ) (h : available O r) :
    heard O s k r (event O s k (receive O r h).enter) ↔
      origin O.domain F.ell (site O r) = origin O.domain F.ell (site O (r+1)) := by
  have det : (F.subst s).mat.det ≠ 0 := (F.same_mat s).symm ▸ F.nonsingular
  have pol : PisotSpec.IsPisotPoly (F.subst s).mat.charpoly F.beta :=
    (F.same_mat s).symm ▸ F.pisot
  rw [at_receiver O s k r h _ rfl]
  exact eq_comm.trans (wait_zero_iff det pol (F.lengths s) h.1 h.2 ((word O).val r) rfl)

theorem heard_at_consumption (k r : ℕ) (h : available O r) :
    heard O s k r (event O s k (receive O r h)) :=
  ⟨h,by rw [sub_self]; exact LorentzChart.zero_mem⟩

theorem arrived_of_heard (k r : ℕ) {y : Event 3} (hit : heard O s k r y) :
    arrived O s k r y := by
  obtain ⟨h,inside⟩ := hit
  let a := receive O r h
  have wait : event O s k a - event O s k a.enter ∈ forwardCone := by
    change ‖spatial _‖ ≤ time _
    rw [space_sub,time_sub,event,event,pos_space,pos_space,pos_time,pos_time]
    have e : a.enter.site = a.site := rfl
    rw [e,sub_self,norm_zero,sub_nonneg]
    exact mul_le_mul_of_nonneg_left a.arrived (pow_nonneg (zero_lt_one.trans F.pisot.2.1).le k)
  exact ⟨h,by rw [← sub_add_sub_cancel y (event O s k a)]; exact LorentzChart.add_mem inside wait⟩

#print axioms heard_at_entry
#print axioms heard_at_consumption
#print axioms arrived_of_heard
end
end Foundations.Logic.Survival.ExactWilson.Local
