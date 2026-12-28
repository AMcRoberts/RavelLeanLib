import research.CausalCylinderSlotTransfer
import research.CausalCylinderCarrier
import Foundations.Substitutions.WilsonTick.RavelTraceSusceptibility

namespace NativePisotInterface.Singular.Past.Wilson.Orbit.Cells.Refinement
open MeasureTheory Filter Topology YangMills Foundations.Substitutions.WilsonTick
open CloverNative Bands CloverNative.Assembly
open JointSpectral JointSpectral.Observer
open scoped Classical
noncomputable section
variable {g : GaugeGroup} {s : ℝ} {N p M q d : ℕ} {J : Type} [Fintype J]

def temporal : Index g → Bool
  | .inl d => decide (d.val.2 = timeAxis)
  | .inr a => decide (a.1.val.2 = timeAxis)

def part (g : GaugeGroup) (s : ℝ) (N p : ℕ) (v : Token)
    (x : Site (ravelLattice g s N p)) (V : Field g) (b : Bool) :=
  ∑ a : Index g, if temporal a = b then component g s N p v x (restrict g s N p V) a else 0

theorem part_total (v : Token) (x : Site (ravelLattice g s N p)) (V : Field g) :
    (∑ b, part g s N p v x V b) = (lattice g s).insertion N p v x (restrict g s N p V) := by
  rw [insertion_exact]
  unfold part
  rw [Finset.sum_comm]
  simp

def jointWeight (g : GaugeGroup) (s : ℝ) (N p : ℕ) (V : Field g) :=
  let W := ravelWilsonFamily g s
  let U := restrict g s N p V
  Real.exp (-W.beta N p * ∑ x, spatialE x U) *
    Real.exp (-W.beta N p * ∑ x, (temporalE x U + temporalE (x - eT _) U)/2) /
    wilsonPartition (ravelLattice g s N p) (W.beta N p) W.haar

theorem jointWeight_eq (g : GaugeGroup) (s : ℝ) (N p : ℕ) (V : Field g) :
    jointWeight g s N p V = density g s N p V := by
  unfold jointWeight density
  dsimp only
  rw [← Real.exp_add,← mul_add,← Finset.sum_add_distrib,← sum_symE_eq_action]
  rfl

def combined (g : GaugeGroup) (s : ℝ) (N p : ℕ) (e : J ≃ Fin d) (v : Fin d → Token)
    (t : WilsonFamily.SeparatedTest d) (V : Field g) :=
  (jointWeight g s N p V : ℂ) * (((lattice g s).mesh N : ℂ)^(4*d) *
    ∑ z : J → Site (ravelLattice g s N p), average e v g s N p t z *
      ∑ b : J → Bool, ∏ j, part g s N p (v (e j)) (z j) V (b j))

theorem combined_exact (g : GaugeGroup) (s : ℝ) (N p : ℕ) (e : J ≃ Fin d)
    (v : Fin d → Token) (t : WilsonFamily.SeparatedTest d) (V : Field g) :
    combined g s N p e v t V =
      (density g s N p V : ℂ) * tested g s N p e v t (restrict g s N p V) := by
  unfold combined tested
  rw [jointWeight_eq]
  simp_rw [← part_total,Fintype.prod_sum]

theorem combined_integral (hs : 0 < s) (N p : ℕ) (e : J ≃ Fin d) (v : Fin d → Token)
    (t : WilsonFamily.SeparatedTest d) :
    (∫ V, combined g s N p e v t V ∂prior g s) = (lattice g s).smear N p v t := by
  refine Eq.trans ?_ (all_levels g hs N p N p e v t).symm
  apply integral_congr_ae
  filter_upwards with V
  rw [combined_exact,← mul_assoc,← Complex.ofReal_mul,carry]

#print axioms combined_integral

open Waiting
open Foundations.Substitutions.YangMills.Spectral
section
variable (ν : History.Law) (i k : ℕ)
local notation "G" => ATG.geometry ν i k

/-- Simultaneous stabilization of the entire original population, including
the marks that stay on the boundary at every later depth. -/
theorem settle :
    ∀ᶠ r in atTop, ∀ u : (G).X [], ∀ law : (G).Sampling r,
      ∀ frame : (G).Occurrences r u → Motion, ∀ sign : (G).Occurrences r u → Bool,
        (retainedClock (G) r u law frame sign, exitClock (G) r u law) =
          if ∃ t, caught ν i u.val t then ((0,1) : ℝ × ℝ) else (1,0) := by
  rw [eventually_all]
  intro u
  by_cases hit : ∃ t, caught ν i u.val t
  · obtain ⟨t,ht⟩ := hit
    filter_upwards [eventually_ge_atTop t] with r hr law frame sign
    have paid := ReCut.carry (hr.trans (Nat.le_add_left r k)) ht
    rw [mark_retained, mark_exit, if_pos paid, if_pos paid, if_pos ⟨t,ht⟩]
  filter_upwards with r law frame sign
  have unpaid : ¬ caught ν i u.val (k+r) := fun h => hit ⟨_,h⟩
  rw [mark_retained, mark_exit, if_neg unpaid, if_neg unpaid, if_neg hit]


/-- The full capacity matrix settles simultaneously, including singular rows. -/
theorem settled_capacity :
    ∀ᶠ r in atTop, (G).capacity r = Matrix.diagonal
      (fun u : (G).X [] => if ∃ t, caught ν i u.val t then (1:ℝ) else 0) := by
  have stable : ∀ᶠ r in atTop, ∀ u : (G).X [],
      caught ν i u.val (k+r) ↔ ∃ t, caught ν i u.val t := by
    rw [eventually_all]
    intro u
    by_cases hit : ∃ t, caught ν i u.val t
    · obtain ⟨t,ht⟩ := hit
      filter_upwards [eventually_ge_atTop t] with r hr
      exact iff_of_true (ReCut.carry (hr.trans (Nat.le_add_left r k)) ht) ⟨t,ht⟩
    exact Eventually.of_forall fun r => ⟨fun h => ⟨k+r,h⟩,fun h => (hit h).elim⟩
  filter_upwards [stable] with r hr
  rw [ATG.capacity_formula]
  exact congrArg Matrix.diagonal (funext fun u => if_congr (hr u) rfl rfl)

/-- The two signed changes occupy disjoint coordinates after settlement.
The field tested at each level may vary with the mark and the history. -/
theorem clock_changes :
    ∀ᶠ r in atTop, ∀ l ≥ r, ∀ u : (G).X [],
      ∀ a : (G).Sampling r, ∀ b : (G).Sampling l,
      ∀ f : (G).Occurrences r u → Motion, ∀ h : (G).Occurrences l u → Motion,
      ∀ σ : (G).Occurrences r u → Bool, ∀ τ : (G).Occurrences l u → Bool,
      ∀ X Y : ℂ,
      ‖(retainedClock (G) l u b h τ : ℂ) * Y - (retainedClock (G) r u a f σ : ℂ) * X‖ +
      ‖(exitClock (G) l u b : ℂ) * Y - (exitClock (G) r u a : ℂ) * X‖ = ‖Y - X‖ := by
  obtain ⟨R,H⟩ := eventually_atTop.1 (settle ν i k)
  filter_upwards [eventually_ge_atTop R] with r hr l hl u a b f h σ τ X Y
  have left := H r hr u a f σ
  have right := H l (hr.trans hl) u b h τ
  by_cases hit : ∃ t, caught ν i u.val t
  · rw [if_pos hit,Prod.mk.injEq] at left right
    simp only [left.1,left.2,right.1,right.2,Complex.ofReal_zero,Complex.ofReal_one,
      zero_mul,one_mul,sub_self,norm_zero,zero_add]
  rw [if_neg hit,Prod.mk.injEq] at left right
  simp only [left.1,left.2,right.1,right.2,Complex.ofReal_zero,Complex.ofReal_one,
    zero_mul,one_mul,sub_self,norm_zero,add_zero]

/-- Both parts use the same configuration, at the two actual resolutions. -/
theorem combined_changes (g : GaugeGroup) (s : ℝ) (m o : ℕ → ℕ)
    {Slots : ℕ → Type} [∀ r, Fintype (Slots r)] (e : ∀ r, Slots r ≃ Fin d) (v : Fin d → Token) (t : WilsonFamily.SeparatedTest d) :
    let read := fun r => combined g s (m r) (o r) (e r) v t
    ∀ᶠ r in atTop, ∀ l ≥ r, ∀ u : (G).X [],
      ∀ a : (G).Sampling r, ∀ b : (G).Sampling l,
      ∀ f : (G).Occurrences r u → Motion, ∀ h : (G).Occurrences l u → Motion,
      ∀ σ : (G).Occurrences r u → Bool, ∀ τ : (G).Occurrences l u → Bool, ∀ V : Field g,
      ‖(retainedClock (G) l u b h τ : ℂ) * read l V -
        (retainedClock (G) r u a f σ : ℂ) * read r V‖ +
      ‖(exitClock (G) l u b : ℂ) * read l V - (exitClock (G) r u a : ℂ) * read r V‖ =
        ‖read l V - read r V‖ := by
  intro read
  filter_upwards [clock_changes ν i k] with r hr l hl u a b f h σ τ V
  exact hr l hl u a b f h σ τ (read r V) (read l V)
end


/-- Moving populations. The two cuts can have different birth levels,
different marks, and different slot types. -/
theorem two_cuts (hs : 0 < s) (ν : History.Law) (i k k' r l : ℕ)
    (u : (ATG.geometry ν i k).X []) (u' : (ATG.geometry ν i k').X [])
    (a : (ATG.geometry ν i k).Sampling r) (b : (ATG.geometry ν i k').Sampling l)
    (f : (ATG.geometry ν i k).Occurrences r u → Motion)
    (h : (ATG.geometry ν i k').Occurrences l u' → Motion)
    (σ : (ATG.geometry ν i k).Occurrences r u → Bool)
    (τ : (ATG.geometry ν i k').Occurrences l u' → Bool)
    {J' : Type} [Fintype J'] (e : J ≃ Fin d) (e' : J' ≃ Fin d)
    (N p M q : ℕ) (v : Fin d → Token) (t : WilsonFamily.SeparatedTest d) :
    let X := ∫ V, combined g s N p e v t V ∂prior g s
    let Y := ∫ V, combined g s M q e' v t V ∂prior g s
    let A := exitClock (ATG.geometry ν i k) r u a
    let B := exitClock (ATG.geometry ν i k') l u' b
    ‖(retainedClock (ATG.geometry ν i k') l u' b h τ : ℂ) * Y -
      (retainedClock (ATG.geometry ν i k) r u a f σ : ℂ) * X‖ +
      ‖(B : ℂ) * Y - (A : ℂ) * X‖ =
        if A = B then ‖(lattice g s).smear M q v t - (lattice g s).smear N p v t‖
        else ‖(lattice g s).smear N p v t‖ + ‖(lattice g s).smear M q v t‖ := by
  dsimp only
  rw [combined_integral hs,combined_integral hs,mark_retained,mark_retained,
    mark_exit,mark_exit]
  by_cases x : caught ν i u.val (k+r) <;> by_cases y : caught ν i u'.val (k'+l) <;>
    simp [x,y,add_comm]

#print axioms settle
#print axioms settled_capacity
#print axioms combined_changes
#print axioms two_cuts
end
end NativePisotInterface.Singular.Past.Wilson.Orbit.Cells.Refinement
