/- Ravel Project, various models
Energy of the arithmetic readings on the native NC sector. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.LatticeMass
import Foundations.Substitutions.Model.SpectralQuadratic

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open PisotSpec PisotSpec.Subst PisotSpec.AdelicSadic PisotSpec.NonunitReturnSeparation
open PisotSpec.ExposedPairExclusion Foundations.Substitutions.Model Matrix
open PisotMassGap PairedOccurrenceEnumeration Betti CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {n p : ℕ} [Fact p.Prime] {F : AdelicSadic.Family n}
local notation "V" => Fin n → ℤ
namespace LatticePool
variable (P : LatticePool F) (a : F.ι)
local notation "C" => P.packet a

def offset (x : P.Node) : V := (P.valid x.val x.property).2.choose

theorem offset_eq (x : P.Node) (v : V) (e : observedLength F.ell v = x.val.2.2) :
    P.offset x = v := by
  apply sub_eq_zero.mp
  apply length_faithful F (Classical.arbitrary F.ι)
  rw [length_sub,e]
  exact sub_eq_zero.mpr (P.valid _ x.property).2.choose_spec

def defect (f : (C).NC → ℝ) : ℝ :=
  ∑ j, (((1-(C).neutralSurvival) *ᵥ f) j)^2

theorem exact_energy [Nonempty (C).NC] (small : P.HasSmall) :
    massGap (C) * speedSquared (C) = (C).neutralGroundEnergy := by
  have mv := (P.moving a small).choose_spec
  exact div_mul_cancel₀ _ ((speedSquared_pos_iff _).mpr mv).ne'

theorem coercive [Nonempty (C).NC] (hn : 2 ≤ n) (f : (C).NC → ℝ)
    (one : ∃ j, f j = 1) : (C).neutralGroundEnergy ≤ P.defect a f := by
  obtain ⟨j,hj⟩ := one
  have h : 1 ≤ ∑ t, (f t)^2 := by
    simpa only [hj,one_pow] using Finset.single_le_sum (f := fun t => (f t)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  have pos := (C).neutral_ground_positive_iff_access.mpr (P.access a hn)
  exact (le_mul_of_one_le_right pos.le h).trans
    (gram_leastEigenvalue_quadratic_bound (1-(C).neutralSurvival) f)

variable {G : Type*} [AddCommGroup G]
open Classical in
def signal (φ : Fin n → (V) →+ G) (j : (C).NC) : ℝ :=
  if ∃ b, φ b (P.offset j.val) ≠ 0 then 1 else 0

def Spans (i : Fin n) : Prop :=
  ∃ S : Finset (V), (∀ v ∈ S, (i,i,observedLength F.ell v) ∈ P.nodes) ∧
    ∀ j : Fin n, ∃ u ∈ S, ∃ v ∈ S, ∃ t : ℤ, (Pi.single j 1 : V) = u + t • v

theorem spanning (F : AdelicSadic.Family n) (hn : 2 ≤ n) (a : F.ι) (i : Fin n) :
    ∃ P : LatticePool F, P.HasSmall ∧ P.Spans i := by
  obtain ⟨S,_,short,gen⟩ := short_generators F a i hn
  obtain ⟨P,small,mem⟩ := lattice_pool F hn i S
  exact ⟨P,small,S,fun v hv => mem v hv i i ⟨(short v hv).2,
    (neg_neg_of_pos ((F.lengths a).1 i)).trans_le (short v hv).1⟩,gen⟩

theorem signal_live {i : Fin n} (gen : P.Spans i) (φ : Fin n → (V) →+ G)
    (b : Fin n) (v : V) (live : φ b v ≠ 0) : ∃ j, P.signal a φ j = 1 := by
  classical
  obtain ⟨S,mem,span⟩ := gen
  have found : ∃ u ∈ S, φ b u ≠ 0 := by
    by_contra! all
    have each (j : Fin n) : φ b (Pi.single j 1) = 0 := by
      obtain ⟨u,hu,w,hw,t,e⟩ := span j
      rw [e,map_add,map_zsmul,all u hu,all w hw,smul_zero,add_zero]
    apply live
    have e : v = ∑ j, v j • (Pi.single j 1 : V) := by
      funext t
      simp [Finset.sum_apply,Pi.single_apply]
    rw [e,map_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [map_zsmul,each,smul_zero]
  obtain ⟨u,hu,hit⟩ := found
  let x : P.Node := ⟨_,mem u hu⟩
  have nc : ¬ coincident x.val := by
    intro h
    have e := length_faithful F a (v:=u) h.2
    exact hit (e ▸ map_zero _)
  let j : (C).NC := ⟨x,(P.nc a x).mpr nc⟩
  have yes : ∃ t, φ t (P.offset j.val) ≠ 0 := ⟨b,by rw [P.offset_eq j.val u rfl]; exact hit⟩
  exact ⟨j,if_pos yes⟩

theorem common_price (hn : 2 ≤ n) (small : P.HasSmall) :
    ∃ E : ℝ, 0 < E ∧ ∀ a : F.ι, ∃ _ : Nonempty (P.packet a).NC,
      0 < massGap (P.packet a) ∧ E ≤ massGap (P.packet a) * speedSquared (P.packet a) := by
  classical
  have ne (a : F.ι) : Nonempty (P.packet a).NC := (P.moving a small).choose
  let E := fun a => (P.packet a).neutralGroundEnergy
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ E Finset.univ_nonempty
  exact ⟨E j,(P.packet j).neutral_ground_positive_iff_access.mpr (P.access j hn),
    fun a => ⟨ne a,(P.positive_mass a hn small).choose_spec,by
      rw [P.exact_energy a small]; exact hj a (Finset.mem_univ _)⟩⟩
end LatticePool

variable (F) (a : F.ι) (i : Fin n) (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom] (d : FirstLevel A p)
local notation "U" => Index → Integral A p
local notation "Q" => projectOrbit A d.basis (principalFrame A d.basis)
local notation "O" => ℤ_[p]
local notation "Y" => principalOrbit A d

/-- Evaluate exactly the row and multiplier of the decoder at a lattice offset.
The parent offset is inflated before reading the matched prefix difference. -/
def prefixRow (s : ℕ) (c : O) (m t : ℕ) (w : List F.ι) (b : Fin n)
    (B : ℤ) (u : U) :=
  B • (positionPhase A d u (F.subst a) b s c m 0 (n*t+w.length)).comp
    (Matrix.toLin' (F.mat^w.length)).toAddMonoidHom

def rowCost (P : LatticePool F) (s : ℕ) (c : O) (m t : ℕ) (w : List F.ι)
    (b : Fin n) (B : ℤ) (u : U) :=
  P.defect a (P.signal a (fun _ => prefixRow F a A d s c m t w b B u))

theorem reading_cost (P : LatticePool F) [Nonempty (P.packet a).NC]
    (hn : 2 ≤ n) (gen : P.Spans i) (s : ℕ) (c : O) (m t : ℕ)
    (w : List F.ι) (b : Fin n) (B : ℤ) (u : U)
    (pair : matchingIndices ((F.block w).img i)) (placed : placedPair F i w pair)
    (live : B • prefixTable F a i A d s c m t w u b pair ≠ 0) :
    (P.packet a).neutralGroundEnergy ≤ rowCost F a A d P s c m t w b B u := by
  apply P.coercive a hn
  obtain ⟨z,hz⟩ := placed
  unfold prefixTable at live
  dsimp only at live
  rw [hz] at live
  exact P.signal_live a gen _ b z live

theorem total_reading_cost (P : LatticePool F) [Nonempty (P.packet a).NC]
    (hn : 2 ≤ n) (gen : P.Spans i) (s : ℕ) (c : O) (m k t : ℕ)
    (w : List F.ι) (b : Fin n) (B : ℤ)
    (pair : matchingIndices ((F.block w).img i)) (placed : placedPair F i w pair)
    (eq : ∀ u : U, B • prefixTable F a i A d s c (m+k) t w u b pair =
      (Q) (m+k) (strand A u k))
    (T : lost A d m k → (U)) (rep : ∀ x, (Q) (m+k) (strand A (T x) k) = x.val) :
    letI := @Fintype.ofFinite (lost A d m k) (lost_finite A d m k)
    ((lossCount A d m k : ℝ)-1) * (P.packet a).neutralGroundEnergy ≤
      ∑ x, rowCost F a A d P s c (m+k) t w b B (T x) := by
  classical
  let := @Fintype.ofFinite (lost A d m k) (lost_finite A d m k)
  let E := (P.packet a).neutralGroundEnergy
  let f := fun x => rowCost F a A d P s c (m+k) t w b B (T x)
  have pay (x : lost A d m k) :
      E ≤ f x + (if x = 0 then E else 0) := by
    by_cases hx : x = 0
    · rw [if_pos hx]
      have nonneg : 0 ≤ f x := Finset.sum_nonneg fun _ _ => sq_nonneg _
      exact le_add_of_nonneg_left nonneg
    · rw [if_neg hx,add_zero]
      apply reading_cost F a i A d P hn gen s c (m+k) t w b B (T x) pair placed
      rw [eq,rep]
      exact fun e => hx (Subtype.ext e)
  have h := Finset.sum_le_sum (s := Finset.univ) fun x _ => pay x
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true] at h
  change ((Nat.card (lost A d m k) : ℝ)-1)*E ≤ ∑ x, f x
  rw [Nat.card_eq_fintype_card,sub_mul,one_mul,sub_le_iff_le_add]
  exact h

/-- A fixed positive energy price, independent of the arithmetic depth,
surface and prime. At each depth the sum runs over the actual common
kernel of the geometric backward maps in the scalar case. -/
theorem stationary_mass_cost (hn : 2 ≤ n) :
    ∃ (P : LatticePool F) (E : ℝ) (N : ℕ), 0 < E ∧
    ∀ a : F.ι, ∃ _ : Nonempty (P.packet a).NC,
      0 < massGap (P.packet a) ∧ E ≤ massGap (P.packet a) * speedSquared (P.packet a) ∧
      ∀ (p : ℕ) [Fact p.Prime], (p : ℤ) ∣ F.mat.det →
      ∃ (s : ℕ) (c : ℤ_[p]), (F.mat.det : ℤ_[p])*c = (p:ℤ_[p])^s ∧ ∀ w : List F.ι, N ≤ w.length →
      ∃ (b : Fin n) (pair : matchingIndices ((F.block w).img i)) (l : ℕ → ℕ) (B : ℕ → ℤ),
        placedPair F i w pair ∧ ∀ (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
          (d : FirstLevel A p), ∃ M r : ℕ,
          (r = 0 ↔ uniformFrames A d.basis) ∧ (r = 0 ∨ 3 ≤ r) ∧
          ∀ k m : ℕ, M ≤ m →
          letI := @Fintype.ofFinite (lost A d m k) (lost_finite A d m k)
          (∀ u : Index → Integral A p,
            B k • prefixTable F a i A d s c (m+k) (l k) w u b pair =
              projectOrbit A d.basis (principalFrame A d.basis) (m+k) (strand A u k)) ∧
          ∀ T : lost A d m k → (Index → Integral A p),
            (∀ x, projectOrbit A d.basis (principalFrame A d.basis) (m+k)
              (strand A (T x) k) = x.val) →
            ((p:ℝ)^(r*k)-1)*E ≤
              ∑ x, rowCost F a A d P s c (m+k) (l k) w b (B k) (T x) := by
  classical
  let a₀ := Classical.arbitrary F.ι
  obtain ⟨P,small,gen⟩ := LatticePool.spanning F hn a₀ i
  obtain ⟨E,ep,price⟩ := P.common_price hn small
  choose N hN using fun a => stationary_decoder F a i hn
  refine ⟨P,E,Finset.univ.sup N,ep,fun a => ?_⟩
  obtain ⟨ne,pm,le⟩ := price a
  refine ⟨ne,pm,le,?_⟩
  intro p hp bad
  obtain ⟨s,c,scale,dec⟩ := hN a p bad
  refine ⟨s,c,scale,fun w hw => ?_⟩
  obtain ⟨b,t,l,B,placed,eq⟩ := dec w ((Finset.le_sup (f:=N) (Finset.mem_univ a)).trans hw)
  refine ⟨b,t,l,B,placed,?_⟩
  intro A _ _ _ d
  obtain ⟨M,r,hr,g⟩ := exact_growth A d
  refine ⟨M,r,hr,three_or_zero A d M r g,fun k m hm => ?_⟩
  let := @Fintype.ofFinite (lost A d m k) (lost_finite A d m k)
  have read := (eq k).2 A d (m+k)
  refine ⟨read,fun T rep => ?_⟩
  have cost := total_reading_cost F a i A d P hn gen s c m k (l k) w b (B k) t placed read T rep
  rw [g m hm k,Nat.cast_pow] at cost
  rw [P.exact_energy a small] at le
  exact (mul_le_mul_of_nonneg_left le (sub_nonneg.mpr
    (one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)))).trans cost

/-- The refinement transport law on the entire offset lattice. -/
theorem prefixRow_transport (s : ℕ) (c : O) (h : (F.mat.det : O)*c = (p:O)^s)
    (m t : ℕ) (w : List F.ι) (b : Fin n) (B : ℤ) (u : U) :
    prefixRow F a A d s c m t w b B u =
      B • positionPhase A d u (F.subst a) b s c m 0 (n*t) := by
  have hs : ((F.subst a).mat.det : O)*c = (p:O)^s := by rw [F.same_mat]; exact h
  apply AddMonoidHom.ext
  intro v
  have step := residue_transport A d u (F.subst a) b s c hs m (n*t) w.length
    (diagonal (F.subst a).mat v)
  rw [act_diag,read_diag,read_diag] at step
  change B • positionPhase A d u (F.subst a) b s c m 0 (n*t+w.length)
    (F.mat^w.length *ᵥ v) = B • positionPhase A d u (F.subst a) b s c m 0 (n*t) v
  rw [← F.same_mat a]
  exact congrArg (fun y => B • y) step

/-- The same signal is fixed by the killed transition precisely
when the entire additive reading vanishes. -/
theorem fixed_signal_iff_zero (P : LatticePool F) [Nonempty (P.packet a).NC]
    (hn : 2 ≤ n) (gen : P.Spans i) {G : Type*} [AddCommGroup G] (φ : (V) →+ G) :
    let f := P.signal a (fun _ => φ)
    (P.packet a).neutralSurvival *ᵥ f = f ↔ φ = 0 := by
  classical
  intro f
  constructor
  · intro fixed
    by_contra nz
    obtain ⟨v,hv⟩ : ∃ v, φ v ≠ 0 := by
      by_contra! h
      exact nz (AddMonoidHom.ext fun v => h v)
    have bound := P.coercive a hn f (P.signal_live a gen (fun _ => φ) i v hv)
    have eq : P.defect a f = 0 := by
      unfold LatticePool.defect
      rw [sub_mulVec,one_mulVec,fixed,sub_self]
      simp
    exact ((P.packet a).neutral_ground_positive_iff_access.mpr
      (P.access a hn)).not_ge (bound.trans_eq eq)
  · intro zero
    have z : f = 0 := by
      funext j
      simp [f,LatticePool.signal,zero]
    rw [z,mulVec_zero]

theorem live_reading_not_fixed (P : LatticePool F) [Nonempty (P.packet a).NC]
    (hn : 2 ≤ n) (gen : P.Spans i) (s : ℕ) (c : O) (m t : ℕ)
    (w : List F.ι) (b : Fin n) (B : ℤ) (u : U)
    (pair : matchingIndices ((F.block w).img i)) (placed : placedPair F i w pair)
    (live : B • prefixTable F a i A d s c m t w u b pair ≠ 0) :
    let f := P.signal a (fun _ => prefixRow F a A d s c m t w b B u)
    (P.packet a).neutralSurvival *ᵥ f ≠ f := by
  intro f fixed
  have z := (fixed_signal_iff_zero F a i P hn gen (prefixRow F a A d s c m t w b B u)).mp fixed
  obtain ⟨v,hv⟩ := placed
  apply live
  unfold prefixTable
  dsimp only
  rw [hv]
  exact DFunLike.congr_fun z v
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
