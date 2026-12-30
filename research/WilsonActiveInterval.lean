import research.WilsonExitTotals
import Foundations.Substitutions.WilsonTick.RavelCloverNativeParity

/-! Positive axial readings at all interior lattice times, and exact
recovery of the finite normalization on rational central elements. -/
namespace Foundations.Logic.Survival.ExactWilson.Modular.MarkedSection
open Foundations.Logic.Survival WilsonSlots
open Foundations.NumberTheory.AbelianSurfaces
open Scalar Scalar.Betti Scalar.ArithmeticDiagram PointCounts ATG
open Foundations.Substitutions.WilsonTick CloverNative CloverNative.Assembly
open NativePisotInterface.Singular.Past.Wilson
open _root_.YangMills
open scoped Classical
noncomputable section

variable {X : Surface.Variety} {M : Model X} {bad : Finset Place} (D : MarkedSection M bad)
  {g : GaugeGroup} {s : ℝ} (b : Thread (Fine.forgetGrid g s))

def rationalWeight (q : ℚ) (e : ℕ) :=
  if nz : q ≠ 0 then
    let a := (Units.mk0 q nz)⁻¹ ^ 4
    (D.read (finiteMap ℚ (Central.scalar a)) e).re * Real.log ((q:ℝ)⁻¹)^2
  else 0

theorem rational_weight {q : ℚ} (pos : 0 < (q:ℝ)) (e : ℕ) :
    D.rationalWeight q e = zoomWeight (q:ℝ) := by
  have nz : q ≠ 0 := by exact_mod_cast pos.ne'
  let a := (Units.mk0 q nz)⁻¹ ^ 4
  have eq := scalar_action D.form D.frame _ _ (Central.scalar_matrix a) 1
  rw [D.unit,mul_one] at eq
  have an : (a.val:ℂ) ≠ 0 := by exact_mod_cast a.ne_zero
  have value : D.read (finiteMap ℚ (Central.scalar a)) e = ((q:ℝ)^8 : ℝ) := by
    rw [D.read_at,← inv_mul_cancel_left₀ (pow_ne_zero 2 an)
      (D.form.val (point D.frame) (finiteMap ℚ (Central.scalar a))),← eq,mul_one]
    change (((((q⁻¹)^4 : ℚ) : ℂ)^2)⁻¹) = _
    rw [Rat.cast_pow,Rat.cast_inv,inv_pow,inv_pow,inv_inv,← pow_mul,Complex.ofReal_pow,
      Complex.ofReal_ratCast]
  rw [rationalWeight,dif_pos nz]
  change (D.read (finiteMap ℚ (Central.scalar a)) e).re * _ = _
  rw [value,Complex.ofReal_re]
  rfl

/-- An exact lower cut on the signal admits a rational radius in the
same cell. At a rational left edge the address itself is retained. -/
private theorem rational_cell {N : ℕ} {r u c : ℝ} (inside : r ∈ resolved N)
    (cp : 0 < c) (hit : u < zoomWeight r * c) :
    ∃ q : ℚ, (q:ℝ) ∈ resolved N ∧ oddScale q N = oddScale r N ∧
      u < zoomWeight q * c := by
  obtain ⟨pos,fit,step⟩ := inside
  let k := oddScale r N
  have range := (UVCells.address (N := N) (j := k) pos).mp rfl
  rcases range.1.eq_or_lt with edge | lower
  · let q : ℚ := (k:ℚ)*2 / ((N:ℚ)+2)
    have eq : (q:ℝ) = r := by
      refine Eq.trans ?_ edge
      simp only [q,UVCells.edge,Rat.cast_div,Rat.cast_mul,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_add]
    exact ⟨q,by rw [eq]; exact ⟨pos,fit,step⟩,by rw [eq],by rwa [eq]⟩
  let l := Real.log r⁻¹
  have lp : 0 < l := Real.log_pos (one_lt_inv_iff₀.mpr ⟨pos,fit.trans_lt radius_lt⟩)
  have den := mul_pos (sq_pos_of_pos lp) cp
  have h : u / (l^2*c) < r^8 := (div_lt_iff₀ den).mpr (by rw [← mul_assoc]; exact hit)
  let root := fun x : ℝ => Real.sqrt (Real.sqrt (Real.sqrt x))
  have comp (x y : ℝ) (yp : 0 < y) : root x < y ↔ x < y^8 := by
    unfold root
    rw [Real.sqrt_lt' yp,Real.sqrt_lt' (sq_pos_of_pos yp),
      Real.sqrt_lt' (sq_pos_of_pos (sq_pos_of_pos yp)),← pow_mul,← pow_mul]
  obtain ⟨q,hq,qr⟩ := exists_rat_btwn (max_lt lower ((comp _ _ pos).mpr h))
  have low := (max_lt_iff.mp hq).1
  have qp : 0 < (q:ℝ) := (Real.sqrt_nonneg _).trans_lt (max_lt_iff.mp hq).2
  have idx := (UVCells.address (j := k) qp).mpr ⟨low.le,qr.trans range.2⟩
  refine ⟨q,⟨qp,qr.le.trans fit,by rw [idx]; exact step⟩,idx,?_⟩
  have q8 := (comp _ _ qp).mp (max_lt_iff.mp hq).2
  apply ((div_lt_iff₀ den).mp q8).trans_le
  rw [zoomWeight,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ lp.le (Real.log_le_log (inv_pos.mpr pos) (inv_anti₀ qp qr.le)) 2)
      cp.le) (pow_nonneg qp.le 8)

def rationalSignal (N p : ℕ) (e : ℚ → ℕ) (q : ℚ) :=
  D.rationalWeight q (e q) * Fine.axialReading g s b 1 N p (oddAddress N q)

def Active : Prop :=
  ∃ N₀, ∀ N ≥ N₀, ∀ p,
    (∀ i, 2 ≤ i → i+2 ≤ (ravelLattice g s N p).val →
      0 < Fine.axialReading g s b 1 N p i) ∧
    (∀ i e, UV.Recut.radius i ∈ resolved N →
      0 < D.uvWeight i e * Fine.axialReading g s b 1 N p (oddAddress N (UV.Recut.radius i))) ∧
    ∀ e, (∀ q : ℚ, (q:ℝ) ∈ resolved N → 0 < D.rationalSignal b N p e q) ∧
      IsLUB (D.rationalSignal b N p e '' {q : ℚ | (q:ℝ) ∈ resolved N}) 1

theorem active (hg : g.IsSimple) (hs : 0 < s) : D.Active b := by
  obtain ⟨K,all⟩ := active_interval hg hs
  obtain ⟨M,peak⟩ := active_grids hg hs
  refine ⟨max K M,fun N hn p => ?_⟩
  have pos := all N ((le_max_left _ _).trans hn) p
  have eq (i) : Fine.axialReading g s b 1 N p i = CloverNative.read g s N p i := by
    rw [Fine.axial_read g s hs,moment_read,one_pow,one_mul]
  have atAddress (r : ℝ) (h : r ∈ resolved N) : 0 < CloverNative.read g s N p (oddAddress N r) := by
    obtain ⟨rp,fit,idx⟩ := h
    have upper := address_fit (N := N) rp fit
    have len : (ravelLattice g s N p).val = 2*((p+1)*(N+2)) := ravel_lattice_even s N p
    have side : N+2 ≤ (p+1)*(N+2) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    exact pos _ (by unfold oddAddress; omega) (by omega)
  have value (r : ℝ) (h : r ∈ resolved N) : 0 < signal g s N p r :=
    mul_pos (zoomWeight_pos h.1 (h.2.1.trans_lt radius_lt)) (atAddress r h)
  refine ⟨fun i lo hi => (pos i lo hi).trans_eq (eq i).symm,fun i e h => ?_,fun e => ?_⟩
  · rw [D.uv_weight,eq]
    exact value _ h
  have read (q : ℚ) (h : (q:ℝ) ∈ resolved N) :
      D.rationalSignal b N p e q = signal g s N p q := by
    rw [rationalSignal,D.rational_weight h.1,eq]
    rfl
  obtain ⟨cap,hit⟩ := scale_at (peak N ((le_max_right _ _).trans hn) p)
  refine ⟨fun q h => (value _ h).trans_eq (read q h).symm,?_,?_⟩
  · rintro _ ⟨q,hq,rfl⟩
    rw [read q hq]
    exact cap _ hq.1 hq.2.1 hq.2.2
  · intro y upper
    apply le_of_not_gt
    intro lt
    obtain ⟨r,rp,fit,idx,high⟩ := hit y lt
    have resolved_r : r ∈ resolved N := ⟨rp,fit,idx⟩
    obtain ⟨q,hq,cell,above⟩ := rational_cell resolved_r (atAddress r resolved_r) high
    have h : y < D.rationalSignal b N p e q := by
      rw [read q hq,signal,oddAddress,cell]
      exact above
    exact h.not_ge (upper ⟨q,hq,rfl⟩)

/-- A common coefficient for the finite central readings. The suprema
are taken at each grid before either refinement order. -/
def TableScale (c : ℝ) : Prop :=
  0 < c ∧ ∃ N₀, ∀ N ≥ N₀, ∀ p, ∀ e : ℚ → ℕ,
    IsLUB ((fun q : ℚ => D.rationalWeight q (e q) *
      Fine.axialReading g s b c N p (oddAddress N q)) '' {q : ℚ | (q:ℝ) ∈ resolved N})
        (CloverNative.target g)

theorem table_scale (hg : g.IsSimple) (hs : 0 < s) :
    ∃! c, D.TableScale b c := by
  obtain ⟨K,all⟩ := D.active b hg hs
  have exactValue (c : ℝ) (N : ℕ) (hn : K ≤ N) (p : ℕ) (e : ℚ → ℕ) :
      IsLUB ((fun q : ℚ => D.rationalWeight q (e q) *
        Fine.axialReading g s b c N p (oddAddress N q)) '' {q : ℚ | (q:ℝ) ∈ resolved N})
        (c^2) := by
    have top := IsLUB.mul_left (sq_nonneg c) ((all N hn p).2.2 e).2
    have eq : (fun v => c^2 * v) ∘ D.rationalSignal b N p e =
        fun q => D.rationalWeight q (e q) * Fine.axialReading g s b c N p (oddAddress N q) := by
      funext q
      rw [Function.comp_apply,rationalSignal,Fine.axial_read g s hs,Fine.axial_read g s hs,
        moment_read,moment_read,one_pow,one_mul,mul_left_comm]
    rwa [← Set.image_comp,eq,mul_one] at top
  have pos : 0 < CloverNative.target g := Wick.amplitude_positive hg
  refine ⟨Real.sqrt (CloverNative.target g),⟨Real.sqrt_pos.mpr pos,K,fun N hn p e => ?_⟩,?_⟩
  · have h := exactValue (Real.sqrt (CloverNative.target g)) N hn p e
    rwa [Real.sq_sqrt pos.le] at h
  · rintro c ⟨cp,M₀,ok⟩
    have val := (exactValue c (max K M₀) (le_max_left _ _) 0 (fun _ => 0)).unique
      (ok _ (le_max_right _ _) 0 (fun _ => 0))
    rw [← val,Real.sqrt_sq cp.le]

end
end Foundations.Logic.Survival.ExactWilson.Modular.MarkedSection
#print axioms Foundations.Logic.Survival.ExactWilson.Modular.MarkedSection.active
#print axioms Foundations.Logic.Survival.ExactWilson.Modular.MarkedSection.table_scale
