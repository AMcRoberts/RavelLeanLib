import Foundations.Substitutions.WilsonTick.RavelCloverNativeWordwiseDemand

/-! # Real reflected reads for both normalized fields, and the complex plaquette on the positive half -/
namespace Foundations.Substitutions.WilsonTick.CloverNative
open MeasureTheory Filter Topology YangMills Set
noncomputable section
variable {g : GaugeGroup} {slope : ℝ}

namespace Bands
open CompactlySupported
open scoped InnerProductSpace
variable {d : ℕ}

namespace Wordwise
variable {m o : ℕ → ℕ} {r : Rows} {H : Densities}
variable {N p K : ℕ}

open Recut (half)
local notation "L" => ravelLattice g slope N p

variable {a b : Letter} {x y : Site (ravelLattice g slope N p)}


def Interior {l : ℕ+} (h : ℕ) (x : Site l) :=
  1 ≤ siteTime x ∧ siteTime x + 2 ≤ h

def Scaled (a : Letter) := a = none ∨ a = traceLetter

theorem canonical (h : a ≠ some none) : Scaled a ∨ ∃ u, a = plaq u := by
  rcases a with _|(_|(_|u))
  · exact .inl (.inl rfl)
  · exact (h rfl).elim
  · exact .inl (.inr rfl)
  · exact .inr ⟨u,rfl⟩

def realRead (g : GaugeGroup) (slope : ℝ) (N p : ℕ) (a : Letter) (x : Site (ravelLattice g slope N p)) :
    HalfRead g slope N p :=
  if a = none then fun U => scale g slope N p * placed (law g slope N p) x U
  else fun U => traceNormalization g slope N * placedRead (law g slope N p) x U

theorem real_cont (g : GaugeGroup) (slope : ℝ) (N p : ℕ) (a : Letter) (x : Site (ravelLattice g slope N p)) :
    Continuous (realRead g slope N p a x) := by
  unfold realRead
  split
  · exact (placed_cont _ _).const_mul _
  · exact (placedRead_continuous _ _).const_mul _

set_option maxHeartbeats 900000
set_option maxRecDepth 4000

theorem trace_eval (x : Site L) (U : Configuration g L) :
    (family g slope).insertion N p (basis traceLetter) x U =
      ((traceNormalization g slope N * (symE x U - sliceMean (law g slope N p)) : ℝ) : ℂ) := by
  simp [family,basis,traceLetter,traceBasis,cloverFamily,criticalFamily,ravelTraceWilsonFamily,
    ravelTraceInsertion, law]

theorem real_pos (hz : 0 < traceNormalization g slope N) (sa : Scaled a)
    (ix : Interior (half N p) x) (U : Configuration g L) :
    (family g slope).insertion N p (basis a) x U = (realRead g slope N p a x (posPart U) : ℂ) := by
  have hl : (L).val = 2*half N p := ravel_lattice_even slope N p
  rcases sa with rfl|rfl
  · refine (insertion_exact hz x U).trans ?_
    rw [realRead,if_pos rfl,placed,
      clover_pos hl ix.1 ix.2]
  · refine (trace_eval x U).trans ?_
    rw [realRead,if_neg (by decide : traceLetter ≠ none),placedRead,
      symE_posPart hl (by unfold half; positivity) ix.1 ix.2]

theorem real_mir (hz : 0 < traceNormalization g slope N) (sa : Scaled a)
    (ix : Interior (half N p) x) (U : Configuration g L) :
    (family g slope).insertion N p (basis a) (reflSite x) U =
      (realRead g slope N p a x (mirPart U) : ℂ) := by
  have hl : (L).val = 2*half N p := ravel_lattice_even slope N p
  rcases sa with rfl|rfl
  · refine (insertion_exact hz (reflSite x) U).trans ?_
    rw [realRead,if_pos rfl,placed,
      clover_mir hl ix.1 ix.2]
  · refine (trace_eval (reflSite x) U).trans ?_
    rw [realRead,if_neg (by decide : traceLetter ≠ none),placedRead,
      symE_mirPart hl (by unfold half; positivity) ix.1 ix.2]

def faceRead (g : GaugeGroup) (slope : ℝ) (N p : ℕ) (u : Directions) (x : Site (ravelLattice g slope N p))
    (X : halfField g slope N p) : ℂ := plaqTrace u x (recon X 1 1)

theorem face_cont (g : GaugeGroup) (slope : ℝ) (N p : ℕ) (u : Directions) (x : Site (ravelLattice g slope N p)) :
    Continuous (faceRead g slope N p u x) :=
  (plaqTrace_continuous u x).comp (recon_continuous.comp
    ((continuous_id.prodMk continuous_const).prodMk continuous_const))

theorem positive_face {l : ℕ+} {h : ℕ} (hl : l.val = 2*h) {x : Site l}
    (u : Directions) (ix : Interior h x) (U : Configuration g l) :
    plaqTrace u x U = plaqTrace u x (recon (posPart (h := h) U) 1 1) := by
  have hp : plaqPos h (x,u) := by
    by_cases hu : u.val.2 = timeAxis
    · exact .inr ⟨hu,ix.2⟩
    exact .inl ⟨hu,lt_trans (Nat.lt_succ_self _) ix.2⟩
  obtain ⟨e₁,e₂,e₃,e₄⟩ := plaqPos_links hl hp
  simp only [plaqTrace,plaquette,recon_pos e₁,recon_pos e₂,recon_pos e₃,recon_pos e₄]
  simp only [ext,dif_pos e₁,dif_pos e₂,dif_pos e₃,dif_pos e₄,posPart]

theorem face_pos (u : Directions) (ix : Interior (half N p) x) (U : Configuration g L) :
    (family g slope).insertion N p (basis (plaq u)) x U = faceRead g slope N p u x (posPart U) := by
  have eq := positive_face (ravel_lattice_even (g := g) slope N p) u ix U
  refine Eq.trans ?_ eq
  simp [basis,plaq,traceBasis,family,cloverFamily,criticalFamily,ravelTraceWilsonFamily]

#print axioms trace_eval
#print axioms real_pos
#print axioms real_mir
#print axioms face_pos
end Wordwise

end Bands

end
end Foundations.Substitutions.WilsonTick.CloverNative
