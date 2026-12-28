import research.CausalCylinderHistorySlots
import research.CausalCylinderOrbit
import Mathlib.Analysis.Real.Cardinality

namespace Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair.HistorySlots
open MeasureTheory Filter Topology _root_.YangMills
open PisotSpec PisotSpec.Subst PisotSpec.IntrinsicTiling
open Foundations.Substitutions.Evolution
open scoped Classical
noncomputable section
variable {g : GaugeGroup} (C : WilsonFamily g) (N p : ℕ) {d n : ℕ}
  {u v : List (Fin n)} (σ : Subst n)

local notation "Λ" => C.period p * C.denominator N

def indexSlots (w : List (Fin n)) (len : (w.flatMap σ.img).length = d) :
    Slot σ w ≃ Fin d :=
  (Equiv.ofBijective _ (place_bijective σ w)).trans (finCongr len)

def slotMoment {J : Type} [Fintype J] (e : J ≃ Fin d)
    (labels : Fin d → C.Token) (z : J → Site (Λ)) : ℂ :=
  ∫ U, ∏ j, C.insertion N p (labels (e j)) (z j) U ∂wilsonLaw g (Λ) (C.beta N p) C.haar

def slotSmear {J : Type} [Fintype J] (e : J ≃ Fin d)
    (labels : Fin d → C.Token) (t : WilsonFamily.SeparatedTest d) : ℂ :=
  (C.mesh N : ℂ) ^ (4*d) * ∑ z : J → Site (Λ),
    t (WithLp.toLp 2 fun j => C.place N p (z (e.symm j))) * slotMoment C N p e labels z

theorem moment_exact {J : Type} [Fintype J] (e : J ≃ Fin d)
    (labels : Fin d → C.Token) (z : J → Site (Λ)) :
    slotMoment C N p e labels z = C.finiteMoment N p labels (z ∘ e.symm) := by
  apply integral_congr_ae
  filter_upwards with U
  refine Fintype.prod_equiv e _ _ ?_
  intro j
  simp only [Function.comp_apply,Equiv.symm_apply_apply]

theorem smear_exact {J : Type} [Fintype J] (e : J ≃ Fin d)
    (labels : Fin d → C.Token) (t : WilsonFamily.SeparatedTest d) :
    slotSmear C N p e labels t = C.smear N p labels t := by
  unfold slotSmear WilsonFamily.smear
  congr 1
  let placements := Equiv.arrowCongr e (Equiv.refl (Site (Λ)))
  refine Fintype.sum_equiv placements _ _ ?_
  intro z
  rw [moment_exact]
  rfl

theorem one_step (eq : ab u = ab v) (len : (u.flatMap σ.img).length = d)
    (labels : Fin d → C.Token) (t : WilsonFamily.SeparatedTest d) :
    let left := indexSlots σ u len
    let right := indexSlots σ v ((same_width σ eq).symm.trans len)
    (∀ j, right (partner σ eq j) = left j) ∧
    slotSmear C N p left labels t = slotSmear C N p right labels t ∧
    slotSmear C N p right labels t = C.smear N p labels t := by
  intro left right
  refine ⟨fun j => Fin.ext (partner_at σ eq j).symm,?_,smear_exact C N p right labels t⟩
  exact (smear_exact C N p left labels t).trans (smear_exact C N p right labels t).symm

open UV.Recut Bands.Wordwise
variable {slope : ℝ} {m o : ℕ → ℕ} {hm : StrictMono m}
  {F : ℕ → ℝ → ℝ} {S : Row g slope m o hm F} {A : History.Family g slope}
  {W : Recut.Tables} {row base : ℕ → History.Law} {rows : Bands.Rows}
  (K : Record A W S row base rows)

theorem paired_smears (x y : Fin n) (i : ℕ) (hs : 0 < slope) (fit : radius i ≤ traceRadius)
    (H : ℕ) :
    ∃ u v : List (Fin n), ∃ eq : ab u = ab v,
      netSheet x y K.law i fit H = TileChains.chain u 0 - TileChains.chain v 0 ∧
      ∀ seq : List (FaceOracle.Rule n), ∀ k : ℕ,
        let τ := Ravel.CA.rule (Ravel.CA.blocks seq k)
        let d := (u.flatMap τ.img).length
        let l := indexSlots τ u (d := d) rfl
        let r := indexSlots τ v (same_width τ eq).symm
        accounted τ eq ∧
        ∀ N p, ∀ labels : Fin d → C.Token, ∀ t : WilsonFamily.SeparatedTest d,
          (∀ j, r (partner τ eq j) = l j) ∧
          slotSmear C N p l labels t = slotSmear C N p r labels t ∧
          slotSmear C N p r labels t = C.smear N p labels t := by
  obtain ⟨u,v,eq,root,levels,_⟩ := wilson_levels K x y i hs fit H
  exact ⟨u,v,eq,root,fun seq k => ⟨(levels seq (fun _ => false) k).2.2.1,
    fun N p labels t => one_step C N p _ eq rfl labels t⟩⟩

#print axioms moment_exact
#print axioms smear_exact
#print axioms one_step
#print axioms paired_smears

section ExactMesh
open Polynomial
open scoped ContDiff

/-- A rational reading at positive parameters, with the exact coefficient
of the atom singled out by evaluation at zero. -/
def rationalRead (f : ℝ → ℂ) (c : ℂ) :=
  ∃ P Q : Polynomial ℂ, Q.eval 0 ≠ 0 ∧ P.eval 0 = c * Q.eval 0 ∧
    ∀ r : ℝ, 0 < r → f r * Q.eval (r:ℂ) = P.eval (r:ℂ)

theorem rational_add {f h : ℝ → ℂ} {c b : ℂ} (hf : rationalRead f c) (hh : rationalRead h b) :
    rationalRead (fun r => f r + h r) (c+b) := by
  obtain ⟨P,Q,q,p,e⟩ := hf
  obtain ⟨A,B,z,a,u⟩ := hh
  refine ⟨P*B+A*Q,Q*B,by rw [eval_mul];exact mul_ne_zero q z,?_,?_⟩
  · rw [eval_add,eval_mul,eval_mul,eval_mul,p,a]
    ring
  intro r rp
  rw [eval_add,eval_mul,eval_mul,eval_mul,← e r rp,← u r rp]
  ring

theorem rational_sum {I : Type} (T : Finset I) (f : I → ℝ → ℂ) (c : I → ℂ)
    (law : ∀ i, rationalRead (f i) (c i)) :
    rationalRead (fun r => ∑ i ∈ T, f i r) (∑ i ∈ T, c i) := by
  induction T using Finset.induction_on with
  | empty => exact ⟨0,1,by simp,by simp,by simp⟩
  | insert i T fresh ih =>
    simp only [Finset.sum_insert fresh]
    exact rational_add (law i) ih

theorem atom_read (a : ℂ) {s : ℝ} (sn : 0 ≤ s) :
    rationalRead (fun r => a * ((r/(r+s):ℝ):ℂ)) (if s = 0 then a else 0) := by
  by_cases z : s = 0
  · subst s
    refine ⟨Polynomial.C a,1,by simp,by simp,?_⟩
    intro r rp
    simp [rp.ne']
  refine ⟨Polynomial.C a * X,X + Polynomial.C (s:ℂ),by simp [z],by simp [z],?_⟩
  intro r rp
  have ne : (r:ℂ)+s ≠ 0 := by exact_mod_cast (add_pos_of_pos_of_nonneg rp sn).ne'
  dsimp only
  rw [eval_add,eval_X,eval_C,eval_mul,eval_C,eval_X,Complex.ofReal_div,Complex.ofReal_add,
    mul_assoc,div_mul_cancel₀ _ ne]

theorem finite_agreement {f h : ℝ → ℂ} {c b : ℂ} (hf : rationalRead f c)
    (hh : rationalRead h b) (ne : c ≠ b) :
    {r : ℝ | 0 < r ∧ f r = h r}.Finite := by
  obtain ⟨P,Q,q,p,e⟩ := hf
  obtain ⟨A,B,z,a,u⟩ := hh
  by_contra many
  have inj := (Set.infinite_image_iff Complex.ofReal_injective.injOn).mpr many
  have eq : P*B = A*Q := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply inj.mono
    rintro _ ⟨r,⟨rp,same⟩,rfl⟩
    simp only [Set.mem_ofPred_eq,eval_mul,← e r rp,← u r rp,same]
    ring
  have val := congrArg (Polynomial.eval (0:ℂ)) eq
  rw [eval_mul,eval_mul,p,a,mul_assoc,mul_assoc,mul_comm (B.eval 0)] at val
  exact ne (mul_right_cancel₀ (mul_ne_zero q z) val)

def testBump : ContDiffBump (0 : Points 1) :=
  ⟨1/8,1/4,by norm_num,by norm_num⟩

def probeTest (r : ℝ) (rp : 0 < r) : WilsonFamily.SeparatedTest 1 :=
  ⟨fun x => (testBump x : ℂ) * ((r / (r+‖x‖^2):ℝ):ℂ),
    (Complex.ofRealCLM.contDiff.comp testBump.contDiff).mul
      (Complex.ofRealCLM.contDiff.comp (contDiff_const.div
        (contDiff_const.add (contDiff_norm_sq ℝ)) (fun x => (add_pos_of_pos_of_nonneg rp (sq_nonneg _)).ne'))),
    by
      apply HasCompactSupport.of_support_subset_isCompact (show IsCompact (tsupport testBump) from testBump.hasCompactSupport)
      intro x hx
      exact subset_tsupport _ (show testBump x ≠ 0 from fun zero => hx (by simp [zero])),
    fun _ _ => Function.injective_of_subsingleton _⟩

#print axioms finite_agreement

def placement {d : ℕ} (z : Fin d → Site (Λ)) : Points d :=
  WithLp.toLp 2 fun i => C.place N p (z i)

theorem placement_zero {d : ℕ} {z : Fin d → Site (Λ)} :
    placement C N p z = 0 ↔ z = 0 := by
  have mp : C.mesh N ≠ 0 := by unfold WilsonFamily.mesh; positivity
  constructor
  · intro h
    funext i l
    have e := congrArg (fun y : Points d => y i l) h
    change C.mesh N * ((z i l).valMinAbs : ℝ) = 0 at e
    have eq := (mul_eq_zero.mp e).resolve_left mp
    apply ZMod.valMinAbs_inj.mp
    change (z i l).valMinAbs = (0 : ZMod (Λ).val).valMinAbs
    simpa only [ZMod.valMinAbs_zero] using (Int.cast_eq_zero.mp eq)
  rintro rfl
  ext i l
  change C.mesh N * (((0 : ZMod (Λ).val).valMinAbs) : ℝ) = 0
  rw [ZMod.valMinAbs_zero,Int.cast_zero,mul_zero]

def originMass (v : Fin 1 → C.Token) :=
  (C.mesh N : ℂ)^4 * C.finiteMoment N p v 0

def responseAt (v : Fin 1 → C.Token) (r : ℝ) :=
  ∑ z : Fin 1 → Site (Λ),
    ((C.mesh N : ℂ)^4 * (testBump (placement C N p z) : ℂ) * C.finiteMoment N p v z) *
      ((r/(r+‖placement C N p z‖^2):ℝ):ℂ)

theorem response_eq (v : Fin 1 → C.Token) {r : ℝ} (rp : 0 < r) :
    responseAt C N p v r = C.smear N p v (probeTest r rp) := by
  rw [responseAt,WilsonFamily.smear,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  change _ = (C.mesh N : ℂ)^4 * (((testBump (placement C N p z):ℂ) *
    ((r/(r+‖placement C N p z‖^2):ℝ):ℂ)) * C.finiteMoment N p v z)
  ring

theorem response_rational (v : Fin 1 → C.Token) :
    rationalRead (responseAt C N p v) (originMass C N p v) := by
  let a := fun z : Fin 1 → Site (Λ) =>
    (C.mesh N : ℂ)^4 * (testBump (placement C N p z) : ℂ) * C.finiteMoment N p v z
  have e : originMass C N p v = ∑ z : Fin 1 → Site (Λ),
      if ‖placement C N p z‖^2 = 0 then a z else 0 := by
    simp only [sq_eq_zero_iff,norm_eq_zero,placement_zero,Finset.sum_ite_eq',Finset.mem_univ,
      if_true,a,(placement_zero C N p).mpr (rfl : (0 : Fin 1 → Site (Λ)) = 0)]
    rw [testBump.one_of_mem_closedBall (Metric.mem_closedBall_self testBump.rIn_pos.le),Complex.ofReal_one,mul_one,originMass]
  rw [e]
  exact rational_sum Finset.univ _ _ fun z => atom_read (a z) (sq_nonneg _)

#print axioms response_rational

theorem test_suitable {r : ℝ} (rp : 0 < r) : C.suitable p (probeTest r rp) := by
  intro x hx i l
  have sub : tsupport (probeTest r rp) ⊆ tsupport testBump := by
    apply closure_mono
    intro z hz
    change testBump z ≠ 0
    intro e
    apply hz
    change ((testBump z:ℂ) * _) = _
    rw [e,Complex.ofReal_zero,zero_mul]
  have loc := sub hx
  rw [testBump.tsupport_eq,Metric.mem_closedBall,dist_zero_right] at loc
  have small : |x i l| ≤ 1/4 := (points_coord_le x i l).trans loc
  have one : (1:ℝ) ≤ (C.period p).val := by exact_mod_cast (C.period p).property
  exact abs_lt.mp (small.trans_lt ((by norm_num : (1:ℝ)/4 < 1/2).trans_le
    (div_le_div_of_nonneg_right one zero_le_two)))

/-- A single smooth test distinguishes all mesh pairs with different
origin weights, even if the starting level is chosen after the test. -/
theorem mesh_test (v : Fin 1 → C.Token) :
    ∃ t : WilsonFamily.SeparatedTest 1, C.suitable p t ∧
      ∀ N M, C.smear N p v t = C.smear M p v t →
        originMass C N p v = originMass C M p v := by
  let bad := fun N M : ℕ => {r : ℝ | 0 < r ∧ responseAt C N p v r = responseAt C M p v r ∧
    originMass C N p v ≠ originMass C M p v}
  have finite (N M : ℕ) : (bad N M).Finite := by
    by_cases h : originMass C N p v = originMass C M p v
    · simp [bad,h]
    exact (finite_agreement (response_rational C N p v) (response_rational C M p v) h).subset
      fun _ hr => ⟨hr.1,hr.2.1⟩
  have count : (⋃ N, ⋃ M, bad N M).Countable :=
    Set.countable_iUnion fun N => Set.countable_iUnion fun M => (finite N M).countable
  have ex : ¬ Set.Icc (1:ℝ) 2 ⊆ ⋃ N, ⋃ M, bad N M := fun sub =>
    (by norm_num : ¬ (2:ℝ) ≤ 1) (Cardinal.Real.Icc_countable_iff.mp (count.mono sub))
  obtain ⟨r,hr,miss⟩ := Set.not_subset.mp ex
  have rp := zero_lt_one.trans_le hr.1
  refine ⟨probeTest r rp,test_suitable C p rp,?_⟩
  intro N M e
  by_contra ne
  exact miss (Set.mem_iUnion.mpr ⟨N,Set.mem_iUnion.mpr ⟨M,rp,by
    rw [response_eq C N p v rp,response_eq C M p v rp,e],ne⟩⟩)

#print axioms mesh_test

theorem changing_mesh (v : Fin 1 → C.Token)
    (zero : Tendsto (fun N => originMass C N p v) atTop (𝓝 0))
    (live : ∀ᶠ N in atTop, originMass C N p v ≠ 0) :
    ∃ t : WilsonFamily.SeparatedTest 1, C.suitable p t ∧
      ∃ᶠ N in atTop, C.smear N p v t ≠ C.smear (N+1) p v t := by
  obtain ⟨t,fit,read⟩ := mesh_test C p v
  refine ⟨t,fit,?_⟩
  intro stuck
  obtain ⟨J,all⟩ := eventually_atTop.mp (stuck.and live)
  have eq (i : ℕ) (le : J ≤ i) : originMass C i p v = originMass C J p v := by
    induction i,le using Nat.le_induction with
    | base => rfl
    | succ i hi ih => exact (read i (i+1) (not_ne_iff.mp (all i hi).1)).symm.trans ih
  have same : Tendsto (fun N => originMass C N p v) atTop (𝓝 (originMass C J p v)) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop J).mono fun n h => (eq n h).symm)
  exact (all J le_rfl).2 (tendsto_nhds_unique same zero)

end ExactMesh

open NativePisotInterface.Singular.Past.Wilson
open Bands Bands.Wordwise
variable {s : ℝ} {φ : ℕ → ℕ} (hφ : StrictMono φ)

theorem plaquette_mesh (g : GaugeGroup) (s : ℝ) (N p : ℕ) (f : Fin d → Directions)
    (t : WilsonFamily.SeparatedTest d) :
    (Orbit.meshModel g s φ hφ).smear N p (basis ∘ (plaq ∘ f)) t =
    (ravelWilsonFamily g s).smear (φ N) p f t := by
  exact bare_smear g s f t _ _

theorem plaquette_orders (g : GaugeGroup) (hs : 0 < s) {o : ℕ → ℕ} (ho : StrictMono o)
    (f : Fin d → Directions) (t : WilsonFamily.SeparatedTest d) :
    let W := Orbit.meshModel g s φ hφ
    (∀ᶠ k in atTop, W.suitable (o k) t) ∧ ∃ row : ℕ → ℂ,
    (∀ p, W.suitable p t → Tendsto (fun N => W.smear N p (basis ∘ (plaq ∘ f)) t) atTop (𝓝 (row p))) ∧
    Tendsto (fun k => row (o k)) atTop (𝓝 (∫ x, t x * ((g.n+1:ℕ):ℂ)^d)) := by
  obtain ⟨ok,row,mesh,volume⟩ := ravel_converges (g := g) hs o ho d f t
  exact ⟨ok,row,fun p fit => ((mesh p fit).comp hφ.tendsto_atTop).congr
    (fun N => (plaquette_mesh hφ g s N p f t).symm),volume⟩

theorem native_changes (g : GaugeGroup) (hs : 0 < s) (f : Fin 1 → Directions) (p : ℕ) :
    let W := Orbit.meshModel g s φ hφ
    let v := basis ∘ (plaq ∘ f)
    ∃ t : WilsonFamily.SeparatedTest 1, W.suitable p t ∧
      ∃ᶠ N in atTop, W.smear N p v t ≠ W.smear (N+1) p v t := by
  let R := ravelWilsonFamily g s
  have mass : Tendsto (fun N => R.finiteMoment N p f 0) atTop (𝓝 (((g.n+1 : ℕ):ℂ)^1)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε ep
    filter_upwards [ravel_moments_tendsto (g := g) hs 1 (ε/2) (half_pos ep)] with N h
    rw [dist_eq_norm]
    exact (h p f 0).trans_lt (half_lt_self ep)
  have pos : (((g.n+1:ℕ):ℂ)^1) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero g.n))
  have small : Tendsto (fun N => (R.mesh N:ℂ)) atTop (𝓝 0) := by
    have h := Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_atTop_add_const_right _ 2 (tendsto_natCast_atTop_atTop (R := ℝ))).inv_tendsto_atTop
    rw [Complex.ofReal_zero] at h
    refine h.congr fun N => ?_
    change (((((N:ℝ)+2)⁻¹:ℝ):ℂ)) = ((((↑(N+2 : ℕ):ℝ)⁻¹:ℝ):ℂ))
    push_cast
    rfl
  have z := (small.pow 4).mul mass
  rw [zero_pow (by decide : 4 ≠ 0),zero_mul] at z
  have nz : ∀ᶠ N in atTop, originMass R N p f ≠ 0 := by
    filter_upwards [mass.eventually (eventually_ne_nhds pos)] with N h
    have mp : R.mesh N ≠ 0 := by unfold WilsonFamily.mesh; positivity
    exact mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr mp)) h
  obtain ⟨t,fit,change⟩ := changing_mesh (refineWilsonMesh R φ hφ) p f
    (z.comp hφ.tendsto_atTop) (hφ.tendsto_atTop.eventually nz)
  refine ⟨t,fit,change.mono fun N h => ?_⟩
  intro eq
  exact h ((plaquette_mesh hφ g s N p f t).symm.trans (eq.trans (plaquette_mesh hφ g s (N+1) p f t)))

#print axioms plaquette_orders
#print axioms native_changes

set_option maxHeartbeats 800000 in
/-- Insertion indices may be relabelled independently at each mesh and volume.
The row and its volume limit are shared by every choice of indexing. -/
theorem slot_orders {m o : ℕ → ℕ} {hm : StrictMono m}
    {F : ℕ → ℝ → ℝ} (S : Row g s m o hm F)
    (le : d ≤ 2) (v : Fin d → Token) (t : WilsonFamily.SeparatedTest d) :
    let W := Orbit.meshModel g s m hm
    (∀ᶠ l in atTop, W.suitable (o l) t) ∧
    ∃ row : ℕ → ℂ,
      (∀ p, W.suitable p t → ∀ J : ℕ → Type, ∀ inst : ∀ N, Fintype (J N),
        ∀ e : ∀ N, J N ≃ Fin d,
          Tendsto (fun N => @slotSmear g W N p d (J N) (inst N) (e N) v t) atTop (𝓝 (row p))) ∧
      Tendsto (fun l => row (o l)) atTop
        (𝓝 (∫ x, t x * Wordwise.extend (Orbit.centeredAnswers S.answers) v x)) := by
  obtain ⟨fit,row,mesh,volume⟩ := Orbit.low_convergence S le v t
  refine ⟨fit,row,?_,volume⟩
  intro p hp J inst e
  exact (mesh p hp).congr fun N => (smear_exact (Orbit.meshModel g s m hm) N p (e N) v t).symm

theorem mesh_and_slots (g : GaugeGroup) (hs : 0 < s) (f : Fin 1 → Directions) (p : ℕ) :
    let W := Orbit.meshModel g s φ hφ
    let v := basis ∘ (plaq ∘ f)
    ∃ t : WilsonFamily.SeparatedTest 1, W.suitable p t ∧
      ∀ J : ℕ → Type, ∀ inst : ∀ N, Fintype (J N), ∀ e : ∀ N, J N ≃ Fin 1,
      ∃ᶠ N in atTop, @slotSmear g W N p 1 (J N) (inst N) (e N) v t ≠
        @slotSmear g W (N+1) p 1 (J (N+1)) (inst (N+1)) (e (N+1)) v t := by
  obtain ⟨t,fit,change⟩ := native_changes hφ g hs f p
  refine ⟨t,fit,?_⟩
  intro J inst e
  apply change.mono
  intro N h eq
  apply h
  exact (smear_exact _ N p (e N) _ _).symm.trans (eq.trans (smear_exact _ (N+1) p (e (N+1)) _ _))

#print axioms slot_orders
#print axioms mesh_and_slots
end
end Foundations.Substitutions.WilsonTick.CloverNative.Assembly.Waiting.ReturnPair.HistorySlots
