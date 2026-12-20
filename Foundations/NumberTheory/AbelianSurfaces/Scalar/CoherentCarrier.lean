/- Ravel Project, various models
One normalized p-adic functional recovered from the actual exit rows.
The same subsequence works for all projections and all Tate threads. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.LiftedCarrier
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open PisotSpec PisotSpec.AdelicSadic Matrix Betti CategoryTheory AlgebraicGeometry Filter Topology
open PisotSpec.Subst PisotSpec.NonunitReturnSeparation
open scoped CategoryTheory.MonObj
noncomputable section
variable {n p : ℕ} [Fact p.Prime]
local notation "V" => Fin n → ℤ
local notation "O" => ℤ_[p]

theorem digit_subsequence (h : ℕ → (V) → ℤ) :
    ∃ (H : (V) → O) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ z k, ∀ᶠ j in atTop, (h (φ j) z : ZMod (p^k)) = PadicInt.toZModPow k (H z) := by
  let f (j : ℕ) (z : V) : O := h j z
  obtain ⟨H,_,φ,mono,lim⟩ := isCompact_univ.tendsto_subseq (x:=f) (fun _ => Set.mem_univ _)
  refine ⟨H,φ,mono,fun z k => ?_⟩
  have hp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have close := Metric.tendsto_nhds.mp (tendsto_pi_nhds.mp lim z)
    ((p:ℝ)^(-(k:ℤ))) (by positivity)
  filter_upwards [close] with j hj
  have e := hj.le
  change dist (h (φ j) z : O) (H z) ≤ _ at e
  rw [dist_eq_norm,PadicInt.norm_le_pow_iff_mem_span_pow,← PadicInt.ker_toZModPow,
    RingHom.mem_ker,map_sub,sub_eq_zero,map_intCast] at e
  exact e

omit [Fact p.Prime] in
theorem scalar_digit_eq {G : Type*} [AddCommGroup G] (x : G) (j k : ℕ)
    (ord : addOrderOf x = p^j) (le : k ≤ j) {b c : ℤ} (eq : b • x = c • x) :
    (b : ZMod (p^k)) = c := by
  have dv : (p:ℤ)^j ∣ b-c := by
    rw [← Int.natCast_pow,← ord,addOrderOf_dvd_iff_zsmul_eq_zero,sub_smul,eq,sub_self]
  rw [← sub_eq_zero,← Int.cast_sub,ZMod.intCast_zmod_eq_zero_iff_dvd,Int.natCast_pow]
  exact (pow_dvd_pow (p:ℤ) le).trans dv

theorem coherent_row {G : Type*} [AddCommGroup G] (x : ℕ → G)
    (ord : ∀ k, addOrderOf (x k) = p^k) (v : V) (h : ℕ → (V) → ℤ)
    (linear : ∀ k, ∃ f : (V) →+ G, f v = x k ∧ ∀ z, f z = h k z • x k) :
    ∃ (H : (V) →+ O) (φ : ℕ → ℕ), StrictMono φ ∧ H v = 1 ∧
      ∀ z k, ∀ᶠ j in atTop, (h (φ j) z : ZMod (p^k)) = PadicInt.toZModPow k (H z) := by
  obtain ⟨H,φ,mono,lim⟩ := digit_subsequence (p:=p) h
  have add (z w : V) : H (z+w) = H z + H w := by
    apply PadicInt.ext_of_toZModPow.mp
    intro k
    obtain ⟨j,e1,e2,e3,le⟩ := ((lim (z+w) k).and ((lim z k).and
      ((lim w k).and (mono.tendsto_atTop (eventually_ge_atTop k))))).exists
    obtain ⟨f,_,hf⟩ := linear (φ j)
    rw [map_add,← e1,← e2,← e3,← Int.cast_add]
    apply scalar_digit_eq _ _ _ (ord (φ j)) le
    rw [add_smul,← hf,← hf,← hf,map_add]
  have unit : H v = 1 := by
    apply PadicInt.ext_of_toZModPow.mp
    intro k
    obtain ⟨j,e,le⟩ := ((lim v k).and (mono.tendsto_atTop (eventually_ge_atTop k))).exists
    obtain ⟨f,hv,hf⟩ := linear (φ j)
    rw [map_one,← e,← Int.cast_one (R:=ZMod (p^k))]
    apply scalar_digit_eq _ _ _ (ord (φ j)) le
    rw [← hf,hv,one_smul]
  exact ⟨AddMonoidHom.mk' H add,φ,mono,unit,lim⟩

variable (F : AdelicSadic.Family n) (a : F.ι) (i : Fin n)
variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
  (d : FirstLevel A p)
local notation "Q" => projectOrbit A d.basis (principalFrame A d.basis)
local notation "Y" => orbitQuotient A d.basis (principalFrame A d.basis)
local notation "U" => Index → Integral A p

def quotientThread (m : ℕ) (u : U) : Tate.ModuleAt p ((Y) m) :=
  ⟨fun k => (Q) m (strand A u k),by
    constructor
    · have z : strand A u 0 = 0 := funext fun i => (u i).property.1
      change (Q) m (strand A u 0) = 0; rw [z,map_zero]
    · intro k
      rw [← map_nsmul]
      exact congrArg ((Q) m) (funext fun i => (u i).property.2 k)⟩

def limitReading (H : (V) →+ O) (l m : ℕ) (u : U) :
    ExitSpace F l →+ Tate.ModuleAt p ((Y) m) where
  toFun x := H x.val.1 • quotientThread A d m u
  map_zero' := by change H 0 • _ = _; rw [map_zero]; exact zero_smul (O) (quotientThread A d m u)
  map_add' x y := by
    change H (x.val.1+y.val.1) • _ = _ + _
    rw [map_add]; exact add_smul (H x.val.1) (H y.val.1) (quotientThread A d m u)

theorem digit_action {G : Type*} [AddCommGroup G] (x : Tate.ModuleAt p G)
    (k : ℕ) (z : ℤ) (c : O) (eq : (z : ZMod (p^k)) = PadicInt.toZModPow k c) :
    z • x.val k = (c • x : Tate.ModuleAt p G).val k := by
  rw [Tate.eval_smul,← Nat.cast_smul_eq_nsmul ℤ,← sub_eq_zero,← sub_smul,
    ← addOrderOf_dvd_iff_zsmul_eq_zero]
  have h := addOrderOf_dvd_of_nsmul_eq_zero (Tate.torsion x k)
  refine dvd_trans (Int.natCast_dvd_natCast.mpr h) ?_
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_natCast,
    Tate.digit_cast _ _ _ le_rfl,eq,sub_self]

theorem limit_eval (v : V) (H : (V) →+ O) (unit : H v = 1) (l m : ℕ) (u : U) :
    limitReading F A d H l m u (exitEquiv F l v) = quotientThread A d m u := by
  change H v • quotientThread A d m u = _
  rw [unit]
  exact one_smul (O) (quotientThread A d m u)

/-- One row in the p-adic limit of the actual first-exit readings.
The eventual index depends on the tested displacement and precision,
and works simultaneously for every quotient and thread. -/
theorem coherent_exit_LCP (hn : 2 ≤ n) (bad : (p:ℤ) ∣ F.mat.det) :
    ∃ (P : LatticePool F) (v : V) (H : (V) →+ O)
      (s : ℕ) (c : O) (b : Fin n) (t : ℕ → ℕ) (B : ℕ → ℤ) (φ : ℕ → ℕ),
      StrictMono φ ∧ H v = 1 ∧ (F.mat.det : O)*c = (p:O)^s ∧
      ∀ α : F.ι, ∃ j : (P.packet α).NC, j.val.val = (i,i,observedLength F.ell v) ∧
        (∃ l u, P.FirstExit α j l u) ∧
        ∀ l u, P.FirstExit α j l u →
          (exitEquiv F l v).val = (v,-u) ∧ HasCarrier (historyLength F.ell F.beta l) ∧
          ¬ HasCarrier F.ell ∧
          (∀ m w, limitReading F A d H l m w (exitEquiv F l v) = quotientThread A d m w) ∧
          ∀ (z : ExitSpace F l) k, ∀ᶠ j in atTop, k ≤ φ j ∧
            ∀ m w, p^(φ j-k) • exitReading F a A d s c m (t (φ j)) b (B (φ j)) l w z =
              (limitReading F A d H l m w z).val k := by
  classical
  obtain ⟨v,s,c,b,t,B,h,ov,prim,scale,eq⟩ := carrier_seed F a i A d hn bad
  let x := fun k => (Q) 0 (strand A d.basis k)
  have ord (k : ℕ) : addOrderOf (x k) = p^k := by
    cases k with
    | zero =>
      have z : strand A d.basis 0 = 0 := funext fun i => (d.basis i).property.1
      simp [x,z]
    | succ k => simpa only [zero_add] using frame_diagonal_order A d 0 k
  obtain ⟨H,φ,mono,unit,lim⟩ := coherent_row x ord v h (fun k =>
    ⟨B k • positionPhase A d d.basis (F.subst a) b s c 0 0 (n*t k),
      (eq k 0 d.basis).1,(eq k 0 d.basis).2⟩)
  obtain ⟨P,_,mem⟩ := lattice_pool F hn i {v}
  have ne : v ≠ 0 := by intro z; rw [z,map_zero] at unit; exact zero_ne_one unit
  let y : P.Node := ⟨_,mem v (Finset.mem_singleton_self _) i i ov⟩
  refine ⟨P,v,H,s,c,b,t,B,φ,mono,unit,scale,fun α => ?_⟩
  have nc : ¬ coincident y.val := fun e => ne (length_faithful F a (v:=v) e.2)
  let j : (P.packet α).NC := ⟨y,(P.nc α y).mpr nc⟩
  have ev : P.offset j.val = v := P.offset_eq _ _ rfl
  refine ⟨j,rfl,P.has_exit α hn j,fun l u path => ?_⟩
  obtain ⟨carrier,wit,orig⟩ := P.exit_carrier α path (ev ▸ ne)
  rw [ev] at wit
  refine ⟨wit,carrier,orig,limit_eval F A d v H unit l,fun z k => ?_⟩
  obtain ⟨w,rfl⟩ := (exitEquiv F l).surjective z
  filter_upwards [lim w k,mono.tendsto_atTop (eventually_ge_atTop k)] with j dig le
  refine ⟨le,fun m y => ?_⟩
  rw [exit_pullback F a A d s c scale,(eq (φ j) m y).2,smul_comm,← map_nsmul]
  have drop : p^(φ j-k) • strand A y (φ j) = strand A y k := by
    simpa only [Nat.add_sub_of_le le] using strand_drop A y (φ j-k) k
  rw [drop]
  exact digit_action (quotientThread A d m y) k (h (φ j) w) (H w) dig

theorem limit_persistence_iff (H : (V) →+ O) (v : V) (unit : H v = 1) (l : ℕ) :
    ¬ uniformFrames A d.basis ↔
      ∃ u : U, ∀ m k, addOrderOf
        ((limitReading F A d H l m u (exitEquiv F l v)).val (k+1)) = p^(k+1) := by
  simp only [limit_eval F A d v H unit]
  constructor
  · exact strand_order A d
  rintro ⟨u,ord⟩ hit
  obtain ⟨M,bound⟩ := bounded_delay A d hit
  have e := bound 1 (M+1) le_rfl _ (strand_kill A u 1)
  rw [← AddMonoidHom.mem_ker,exact_kernel] at e
  have z := (project_zero A d.basis (principalFrame A d.basis) (M+1) _).mpr e
  have o := ord (M+1) 0
  change addOrderOf ((Q) (M+1) (strand A u 1)) = p^1 at o
  rw [z,addOrderOf_zero,pow_one] at o
  exact (Fact.out : p.Prime).ne_one o.symm
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
