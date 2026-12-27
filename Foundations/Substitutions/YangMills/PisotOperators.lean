import Foundations.Substitutions.YangMills.PisotSpacetime
import Foundations.Substitutions.Evolution.SubstitutionGauge

/-! Algebraic action of D+1 insertions in the native mass-shell L².
The choice of independent packets is a choice of linear coordinates.
No boundedness or compatibility with the Hilbert adjoint is presumed. -/
namespace Foundations.Substitutions.YangMills.Spectral
open MeasureTheory Set Evolution Evolution.LorentzChart Evolution.CausalSectors
open Model Model.PisotMassGap Model.NativeMass
open scoped InnerProductSpace ENNReal Classical Cardinal
noncomputable section

variable {L V : Type} [DecidableEq L] [Fintype V] [DecidableEq V]
    (C : CompletePacket L V ℝ) [Nonempty C.NC]

abbrev Physical := Lp ℂ 2 (law C)

private def band (j : ℕ) : Set Momentum :=
  {p | (j : ℝ) < ‖space p‖ ∧ ‖space p‖ < (j : ℝ) + 1}

private theorem band_meas (j : ℕ) : MeasurableSet (band j) :=
  ((isOpen_lt continuous_const space_cont.norm).inter
    (isOpen_lt space_cont.norm continuous_const)).measurableSet

private theorem band_off (j : ℕ) : (0 : Momentum) ∉ band j := by
  intro h
  have a : (j : ℝ) < ‖(0 : Spatial)‖ := h.1
  rw [norm_zero] at a
  exact (Nat.cast_nonneg j).not_gt a

private theorem band_mass (j : ℕ) : 0 < law C (band j) ∧ law C (band j) < ⊤ := by
  let U := {p : Spatial | (j : ℝ) < ‖p‖ ∧ ‖p‖ < (j : ℝ) + 1}
  have eq : shell C ⁻¹' band j = (univ : Set (MassPhase C)) ×ˢ U := by
    ext x
    simp only [mem_preimage, band, mem_ofPred_eq, shell_space, mem_prod, mem_univ, true_and, U]
  rw [law, Measure.add_apply, Measure.dirac_apply' _ (band_meas j),
    indicator_of_notMem (band_off j), zero_add, Measure.map_apply (shell_cont C).measurable
      (band_meas j), eq, Measure.prod_prod]
  have := phaseNormalized C
  rw [measure_univ, one_mul]
  obtain ⟨r,hr,hr'⟩ := exists_between (lt_add_one (j : ℝ))
  obtain ⟨p,hp⟩ := exists_norm_eq Spatial ((Nat.cast_nonneg j).trans hr.le)
  have op : IsOpen U := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  refine ⟨op.measure_pos volume ⟨p,by change _ < ‖p‖ ∧ ‖p‖ < _; rw [hp]; exact ⟨hr,hr'⟩⟩,?_⟩
  apply lt_of_le_of_lt _ (measure_ball_lt_top (μ := volume) (x := (0 : Spatial)) (r := (j : ℝ)+1))
  exact measure_mono fun y hy => Metric.mem_ball.mpr ((dist_zero_right y).symm ▸ hy.2)

private def packetAt (j : ℕ) : Physical C :=
  indicatorConstLp 2 (band_meas j) (band_mass C j).2.ne (1 : ℂ)

private theorem packet_read (j : ℕ) :
    ⇑(packetAt C j) =ᵐ[law C] (band j).indicator (fun _ => (1:ℂ)) :=
  indicatorConstLp_coeFn ..

private theorem packet_orth {x y : Physical C} {s t : Set Momentum}
    (hx : ⇑x =ᵐ[law C] s.indicator (fun _ => (1:ℂ)))
    (hy : ⇑y =ᵐ[law C] t.indicator (fun _ => (1:ℂ)))
    (off : ∀ p ∈ s, p ∉ t) : ⟪x,y⟫_ℂ = 0 := by
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [hx,hy] with p a b
  rw [a,b]
  by_cases h : p ∈ s
  · rw [indicator_of_notMem (off p h), inner_zero_right,Pi.zero_apply]
  · rw [indicator_of_notMem h, inner_zero_left,Pi.zero_apply]

theorem independent_packets (hp : 0 < massGap C) :
    ∃ w : ℕ → ↥(ℂ ∙ vacuum C hp)ᗮ, LinearIndependent ℂ w := by
  have off (i j : ℕ) (h : i < j) (p : Momentum) (a : p ∈ band i) (b : p ∈ band j) : False := by
    have le : (i : ℝ) + 1 ≤ (j : ℝ) := by
      rw [← Nat.cast_succ]
      exact Nat.cast_le.mpr h
    exact (lt_of_lt_of_le a.2 le).not_ge b.1.le
  have li : LinearIndependent ℂ (packetAt C) := by
    apply linearIndependent_of_ne_zero_of_inner_eq_zero
    · intro j
      apply norm_pos_iff.mp
      rw [packetAt,norm_indicatorConstLp two_ne_zero (by simp : (2 : ℝ≥0∞) ≠ ⊤), norm_one, one_mul]
      exact Real.rpow_pos_of_pos (ENNReal.toReal_pos (band_mass C j).1.ne' (band_mass C j).2.ne) _
    intro i j h
    apply packet_orth C (packet_read C i) (packet_read C j)
    intro p a b
    exact (lt_or_gt_of_ne h).elim (fun u => off i j u p a b) (fun u => off j i u p b a)
  let K := (ℂ ∙ vacuum C hp)ᗮ
  have mem (j : ℕ) : packetAt C j ∈ K := by
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    apply packet_orth C (vacuum_ae C hp) (packet_read C j)
    rintro _ rfl
    exact band_off j
  exact ⟨fun j => ⟨packetAt C j,mem j⟩, LinearIndependent.of_comp K.subtype li⟩

variable {n : ℕ} {ι : Type} (P : ι → Probe n)

/-- All finite ordered products, including repeated writes at a single site. -/
def response : List (ι × Addr n) → Amplitude n
  | [] => fun _ => 1
  | a :: w => (P a.1).op a.2 (response w)

def cyclic : Submodule ℂ (Amplitude n) := Submodule.span ℂ (range (response P))

def unitResponse : cyclic P := ⟨response P [], Submodule.subset_span ⟨[],rfl⟩⟩

theorem invariant_response (i : ι) (x : Addr n) (v : Amplitude n) (hv : v ∈ cyclic P) :
    (P i).op x v ∈ cyclic P := by
  induction hv using Submodule.span_induction with
  | mem v h =>
    obtain ⟨w,rfl⟩ := h
    exact Submodule.subset_span ⟨(i,x)::w,rfl⟩
  | zero => rw [map_zero]; exact (cyclic P).zero_mem
  | add a b _ _ ha hb => rw [map_add]; exact (cyclic P).add_mem ha hb
  | smul a b _ hb => rw [map_smul]; exact (cyclic P).smul_mem a hb

def localAction (i : ι) (x : Addr n) : Module.End ℂ (cyclic P) :=
  ((P i).op x).restrict (invariant_response P i x)

variable (hp : 0 < massGap C) (F : FaceOracle.Field n)

/-- Preserve the vacuum reading and separate the centered responses on
the nonvacuum part of the same mass-shell law. -/
structure Realization where
  encode : cyclic P →ₗ[ℂ] Physical C
  decode : Physical C →ₗ[ℂ] cyclic P
  recover : ∀ v, decode (encode v) = v
  initial : encode (unitResponse P) = vacuum C hp
  evaluate : ∀ v, ⟪vacuum C hp, encode v⟫_ℂ = v.val F


theorem realize [Countable ι] : Nonempty (Realization C P hp F) := by
  obtain ⟨w,hw⟩ := independent_packets C hp
  have small : Module.rank ℂ (cyclic P) ≤ Cardinal.mk ℕ := by
    rw [Cardinal.mk_nat]
    exact (rank_span_le _).trans (Cardinal.mk_range_le.trans Cardinal.mk_le_aleph0)
  obtain ⟨J,hJ⟩ := Module.Free.exists_linearMap_injective_of_linearIndependent_of_rank_le hw small
  let ev : cyclic P →ₗ[ℂ] ℂ := (LinearMap.proj F).comp (cyclic P).subtype
  let centered : Module.End ℂ (cyclic P) := LinearMap.id - ev.smulRight (unitResponse P)
  let K := (ℂ ∙ vacuum C hp)ᗮ
  let E := ev.smulRight (vacuum C hp) + K.subtype.comp (J.comp centered)
  have value (v : cyclic P) : ⟪vacuum C hp,E v⟫_ℂ = v.val F := by
    change ⟪vacuum C hp, ev v • vacuum C hp + (J (centered v)).val⟫_ℂ = _
    rw [inner_add_right,inner_smul_right,inner_self_eq_norm_sq_to_K,vacuum_unit,
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp (J (centered v)).property,
      RCLike.ofReal_one, one_pow, mul_one, add_zero]
    rfl
  have inj : Function.Injective E := by
    intro a b h
    have eq : ev a = ev b := (value a).symm.trans ((congrArg (fun z => ⟪vacuum C hp,z⟫_ℂ) h).trans (value b))
    change ev a • vacuum C hp + (J (centered a)).val =
      ev b • vacuum C hp + (J (centered b)).val at h
    rw [eq] at h
    have e := hJ (Subtype.ext (add_left_cancel h))
    change a - ev a • unitResponse P = b - ev b • unitResponse P at e
    rw [eq] at e
    exact sub_left_inj.mp e
  obtain ⟨D,hD⟩ := E.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  refine ⟨⟨E,D,fun v => DFunLike.congr_fun hD v,?_,value⟩⟩
  have e : ev (unitResponse P) = 1 := rfl
  have z : centered (unitResponse P) = 0 := by
    change unitResponse P - ev (unitResponse P) • unitResponse P = 0
    rw [e,one_smul,sub_self]
  change ev (unitResponse P) • vacuum C hp + K.subtype (J (centered (unitResponse P))) = _
  rw [z,map_zero,map_zero,e,one_smul,add_zero]

namespace Realization
variable {C P hp F} (R : Realization C P hp F)

def operator (i : ι) (x : Addr n) : Module.End ℂ (Physical C) :=
  R.encode.comp ((localAction P i x).comp R.decode)

theorem intertwine (i : ι) (x : Addr n) (v : cyclic P) :
    R.operator i x (R.encode v) = R.encode (localAction P i x v) := by
  simp only [operator,LinearMap.comp_apply,R.recover]

def ordered : List (ι × Addr n) → Physical C
  | [] => vacuum C hp
  | a :: w => R.operator a.1 a.2 (ordered w)

theorem ordered_eq (w : List (ι × Addr n)) :
    R.ordered w = R.encode ⟨response P w,Submodule.subset_span ⟨w,rfl⟩⟩ := by
  induction w with
  | nil => exact R.initial.symm
  | cons a w ih => rw [ordered,ih,R.intertwine]; rfl

theorem moment (w : List (ι × Addr n)) :
    ⟪vacuum C hp,R.ordered w⟫_ℂ = response P w F := by
  rw [R.ordered_eq,R.evaluate]

theorem commute (i j : ι) {x y : Addr n} (xy : ¬ FaceOracle.prior x y)
    (yx : ¬ FaceOracle.prior y x) : Commute (R.operator i x) (R.operator j y) := by
  show R.operator i x * R.operator j y = R.operator j y * R.operator i x
  apply LinearMap.ext
  intro v
  simp only [Module.End.mul_apply,operator,LinearMap.comp_apply,R.recover]
  apply congrArg R.encode
  apply Subtype.ext
  exact DFunLike.congr_fun ((P i).commute (P j) xy yx).eq (R.decode v).val


variable {d : ℕ}

def smeared (i : ι) (sites : Finset (Addr n)) (place : Addr n → Event d)
    (f : Event d → ℂ) : Module.End ℂ (Physical C) :=
  ∑ x ∈ sites, f (place x) • R.operator i x

theorem smear_action (i : ι) (sites : Finset (Addr n)) (place : Addr n → Event d)
    (f : Event d → ℂ) (v : Physical C) :
    R.smeared i sites place f v =
      R.encode (∑ x ∈ sites, f (place x) • localAction P i x (R.decode v)) := by
  simp only [smeared, LinearMap.sum_apply, LinearMap.smul_apply, operator,
    LinearMap.comp_apply, map_sum, map_smul]

theorem smear_decode (i : ι) (sites : Finset (Addr n)) (place : Addr n → Event d)
    (f : Event d → ℂ) (v : Physical C) :
    (R.decode (R.smeared i sites place f v)).val =
      smear (P i) sites place f (R.decode v).val := by
  rw [R.smear_action,R.recover]
  change (cyclic P).subtype _ = _
  simp only [map_sum,map_smul,smear,LinearMap.sum_apply,LinearMap.smul_apply]
  rfl

theorem smear_exchange (i j : ι) (A B : Finset (Addr n)) (place : Addr n → Event d)
    (f g : Event d → ℂ)
    (h : ∀ a : Amplitude n, smear (P i) A place f (smear (P j) B place g a) =
      smear (P j) B place g (smear (P i) A place f a)) (v : Physical C) :
    R.smeared i A place f (R.smeared j B place g v) =
      R.smeared j B place g (R.smeared i A place f v) := by
  have recover (l : ι) (S : Finset (Addr n)) (t : Event d → ℂ) (u : Physical C) :
      R.encode (R.decode (R.smeared l S place t u)) = R.smeared l S place t u := by
    rw [R.smear_action,R.recover]
  rw [← recover i A f (R.smeared j B place g v), ← recover j B g (R.smeared i A place f v)]
  apply congrArg R.encode
  apply Subtype.ext
  rw [R.smear_decode,R.smear_decode,R.smear_decode,R.smear_decode,h]

end Realization

open PisotSpec PisotSpec.Subst

/-- A single family includes every refinement depth, with no cutoff in
the number of insertions or the number of visits to a site. -/
def modeFamily {d : ℕ} {σ : Subst (d+1)} (hσ : σ.InvertiblePisot)
    (I : ι → Insertion (d+1)) (a : ℕ × ι) : Probe (d+1) :=
  (I a.2).atCut (FaceOracle.Cut.modes σ hσ.2.choose hσ.2.choose_spec hσ.1 a.1)

theorem physical_locality {d : ℕ} {σ : Subst (d+1)} {ℓ : Fin (d+1) → ℝ}
    (hσ : σ.InvertiblePisot) (loc : PisotLorentz.LocalMoments σ ℓ)
    (I : ι → Insertion (d+1)) {G : FaceOracle.Field (d+1)}
    (R : Realization C (modeFamily hσ I) hp G) :
    ∃ L : (Fin (d+1) → ℝ) →ₗ[ℝ] Event d, Function.Injective L ∧
      (∀ v, time (L v) = ℓ ⬝ᵥ v) ∧
      ∀ᶠ k in Filter.atTop, ∀ (origin : Addr (d+1)) (i j : ι)
        (A B : Finset (Addr (d+1))) (f g : Event d → ℂ),
        (∀ x ∈ tsupport f, ∀ y ∈ tsupport g, minkowskiSquare (x-y) < 0) →
        let cut := FaceOracle.Cut.modes σ hσ.2.choose hσ.2.choose_spec hσ.1 k
        let place := fun x => L (real (cut.place origin x))
        ∀ v : Physical C,
          R.smeared (k,i) A place f (R.smeared (k,j) B place g v) =
          R.smeared (k,j) B place g (R.smeared (k,i) A place f v) := by
  obtain ⟨L,inj,tm,comm⟩ := loc.spectral hσ.2.choose_spec hσ.1
  refine ⟨L,inj,tm,comm.mono ?_⟩
  intro k hk origin i j A B f g sep cut place
  apply R.smear_exchange
  exact fun v => hk origin (I i) (I j) A B f g sep 1 1 v


open Evolution.SubstitutionGauge

/-- A torus winding multiplies the entire insertion, including its write.
This records global holonomy even when all local plaquettes are flat. -/
def winding {σ : Subst n} {k l : ℕ}
    (ρ : Multiplicative (Charge σ k) →* ℂˣ) (x : Site n l) (i : Fin n)
    (A : Probe n) : Probe n :=
  { A with weight := fun hit => (holonomy (substGauge σ k ρ) x i).val * A.weight hit }

theorem winding_detected {σ : Subst n} {k l : ℕ}
    (ρ : Multiplicative (Charge σ k) →* ℂˣ) (faithful : Function.Injective ρ)
    (x : Site n l) (i : Fin n) (A : Probe n)
    (R : Realization C (fun b : Bool => if b then winding ρ x i A else A) hp F)
    (a : Addr n) (v : Physical C) (nz : R.operator false a v ≠ 0) :
    R.operator true a v = R.operator false a v ↔
      l • (Pi.single i 1 : Addr n) ∈ supercounts σ k := by
  let z := holonomy (substGauge σ k ρ) x i
  have scaled : R.operator true a v = (z : ℂ) • R.operator false a v := by
    unfold Realization.operator
    simp only [LinearMap.comp_apply]
    rw [← map_smul R.encode]
    apply congrArg R.encode
    apply Subtype.ext
    funext G
    exact mul_assoc (z : ℂ) (A.weight (A.out G a)) ((R.decode v).val (A.write a G))
  rw [scaled, ← closes_iff ρ faithful x i]
  change _ ↔ z = 1
  constructor
  · intro h
    apply Units.ext
    exact smul_left_injective ℂ nz (h.trans (one_smul ℂ _).symm)
  · intro h
    rw [h,Units.val_one,one_smul]

end
end Foundations.Substitutions.YangMills.Spectral

#print axioms Foundations.Substitutions.YangMills.Spectral.realize
#print axioms Foundations.Substitutions.YangMills.Spectral.Realization.moment
#print axioms Foundations.Substitutions.YangMills.Spectral.physical_locality
#print axioms Foundations.Substitutions.YangMills.Spectral.winding_detected
