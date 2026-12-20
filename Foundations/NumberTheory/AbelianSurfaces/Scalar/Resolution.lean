/- Ravel Project, various models
Finite-column argument for the scalar-two Taylor return. See docs/AbelianSurfaces.md.
The proof uses cycles and boundaries, without a spectral sequence API. -/
import Mathlib

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar
noncomputable section

section Correction
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y]

/-- Successively remove the leading column of a cycle. The lifting
condition concerns just the associated graded column: the difference
only has to lie one filtration step deeper. -/
theorem correct_columns (d : X →+ Y) (cycles : AddSubgroup Y)
    (F : ℕ → AddSubgroup X) (G : ℕ → AddSubgroup Y)
    (decreasing : Antitone F)
    (boundaries : ∀ x, d x ∈ cycles)
    (start stop : ℕ) (last : G stop = ⊥)
    (cancel : ∀ j, start ≤ j → j < stop → ∀ y ∈ G j, y ∈ cycles →
       ∃ x ∈ F j, y - d x ∈ G (j+1))
    (le : start ≤ stop) (y : Y) (mem : y ∈ G start) (closed : y ∈ cycles) :
    ∃ x ∈ F start, d x = y := by
  by_cases done : start = stop
  · rw [done,last] at mem
    exact ⟨0,(F start).zero_mem,by rw [map_zero]; exact (show y = 0 from mem).symm⟩
  have lt : start < stop := lt_of_le_of_ne le done
  obtain ⟨x,hx,next⟩ := cancel start le_rfl lt y mem closed
  obtain ⟨z,hz,dz⟩ := correct_columns d cycles F G decreasing boundaries (start+1)
    stop last (fun j ge => cancel j (Nat.le_trans (Nat.le_succ _) ge)) lt (y-d x)
    next (cycles.sub_mem closed (boundaries x))
  exact ⟨z+x,(F start).add_mem (decreasing (Nat.le_succ _) hz) hx,
    by rw [map_add,dz,sub_add_cancel]⟩
termination_by stop-start

/-- A split diagonal contraction supplies the requisite one-column
correction. No nilpotence of the coefficient ring is needed here. -/
theorem correction_of_contraction (d : X →+ Y) (cycles : AddSubgroup Y)
    (F : ℕ → AddSubgroup X) (G : ℕ → AddSubgroup Y) (j : ℕ)
    (h : Y →+ X) (vertical : X →+ Y)
    (preserve : ∀ y ∈ G j, h y ∈ F j)
    (contract : ∀ y ∈ G j, y ∈ cycles → y - vertical (h y) ∈ G (j+1))
    (raise : ∀ x ∈ F j, d x - vertical x ∈ G (j+1)) :
    ∀ y ∈ G j, y ∈ cycles → ∃ x ∈ F j, y - d x ∈ G (j+1) := by
  intro y hy cyc
  have m := preserve y hy
  refine ⟨h y,m,?_⟩
  convert (G (j+1)).sub_mem (contract y hy cyc) (raise _ m) using 1
  abel
end Correction

/-- The three degrees around the middle and the next cycles. Filtration
index counts shifted labels. The zeroth column has already been replaced
by its middle module. In degree n+1 column one has the sole possible
obstruction W, and higher columns are exact in that degree. -/
structure Resolution (V W : Type) [AddCommGroup V] [AddCommGroup W] where
  M : Type
  X : Type
  Y : Type
  [mgroup : AddCommGroup M]
  [xgroup : AddCommGroup X]
  [ygroup : AddCommGroup Y]
  prev : M →+ X
  d : X →+ Y
  cycles : AddSubgroup Y
  chain : ∀ m, d (prev m) = 0
  square : ∀ x, d x ∈ cycles
  FM : ℕ → AddSubgroup M
  FX : ℕ → AddSubgroup X
  FY : ℕ → AddSubgroup Y
  decM : Antitone FM
  decX : Antitone FX
  stop : ℕ
  length : 1 ≤ stop
  lastX : FX stop = ⊥
  lastY : FY stop = ⊥
  seed : V →+ X
  top : X →+ V
  detect : Y →+ W
  top_seed : ∀ v, top (seed v) = v
  top_zero : ∀ x, top x = 0 ↔ x ∈ FX 1
  initial : ∀ v, d (seed v) ∈ FY 1
  degree_n : ∀ j, 1 ≤ j → j < stop → ∀ x ∈ FX j, d x = 0 →
    ∃ m ∈ FM j, x - prev m ∈ FX (j+1)
  degree_succ : ∀ j, 1 ≤ j → j < stop → ∀ y ∈ FY j, y ∈ cycles →
    (j = 1 → detect y = 0) → ∃ x ∈ FX j, y - d x ∈ FY (j+1)

attribute [instance] Resolution.mgroup Resolution.xgroup Resolution.ygroup

namespace Resolution
variable {V W : Type} [AddCommGroup V] [AddCommGroup W] (R : Resolution V W)

def first : V →+ W := R.detect.comp (R.d.comp R.seed)

/-- Existence of a representative with exactly the prescribed leading
term. Higher corrections are confined to the positive columns. -/
theorem lift (v : V) (h : R.first v = 0) :
    ∃ x : R.X, R.d x = 0 ∧ R.top x = v := by
  -- Only the first correction needs the singleton equation.
  by_cases one : R.stop = 1
  · have m := R.initial v
    rw [← one,R.lastY] at m
    exact ⟨R.seed v,m,R.top_seed v⟩
  have lt : 1 < R.stop := lt_of_le_of_ne R.length (Ne.symm one)
  obtain ⟨u,hu,rem⟩ := R.degree_succ 1 le_rfl lt _ (R.initial v)
    (R.square _) (fun _ => h)
  obtain ⟨w,hw,ew⟩ := correct_columns R.d R.cycles R.FX R.FY R.decX R.square 2
    R.stop R.lastY (fun j ge hj y hy cy =>
      R.degree_succ j (by omega) hj y hy cy (by omega)) lt _ rem
        (R.cycles.sub_mem (R.square _) (R.square _))
  have firstW := (R.top_zero w).mpr (R.decX (by decide : 1 ≤ 2) hw)
  refine ⟨R.seed v-u-w,?_,?_⟩
  · rw [map_sub,map_sub,ew,sub_self]
  · rw [map_sub,map_sub,R.top_seed,(R.top_zero _).mpr hu,firstW,sub_zero,sub_zero]

/-- The leading term detects a closed representative modulo boundaries. -/
theorem boundary (x : R.X) (closed : R.d x = 0) (top : R.top x = 0) :
    ∃ m : R.M, R.prev m = x := by
  obtain ⟨m,_,eq⟩ := correct_columns R.prev R.d.ker R.FM R.FX R.decM
    (fun a => R.chain a) 1 R.stop R.lastX
    (fun j hj lt y hy cycle => R.degree_n j hj lt y hy cycle) R.length x
    ((R.top_zero x).mp top) closed
  exact ⟨m,eq⟩

/-- The analytic comparison and first-face identity are chain-level
data. Killing the shifted operator on the original column suffices:
its lift need only be zero modulo boundaries. -/
theorem finite_image {P H Q L : Type} [AddCommGroup P] [AddCommGroup H] [AddCommGroup Q]
    (horizontal : L → V →+ V) (up : L → R.X →+ R.X)
    (closedUp : ∀ l x, R.d x = 0 → R.d (up l x) = 0)
    (inter : ∀ l x, R.d x = 0 → R.top (up l x) = horizontal l (R.top x))
    (finite : R.X →+ P) (analytic : V →+ Q) (includeQ : P →+ Q)
    (face : P →+ (L → H)) (readout : L → R.X →+ H)
    (square : ∀ x, R.d x = 0 → includeQ (finite x) = analytic (R.top x))
    (edge : ∀ l x, R.d x = 0 → face (finite x) l = readout l (up l x))
    (kills : ∀ l m, readout l (R.prev m) = 0)
    (v : V) (good : R.first v = 0) (weight : ∀ l, horizontal l v = 0)
    (nz : analytic v ≠ 0) : ∃ p : P, p ≠ 0 ∧ face p = 0 := by
  obtain ⟨x,hx,lead⟩ := R.lift v good
  refine ⟨finite x,fun e => nz ?_,?_⟩
  · rw [← lead,← square x hx,e,map_zero]
  · funext l
    have top : R.top (up l x) = 0 := by rw [inter l x hx,lead,weight]
    obtain ⟨m,eq⟩ := R.boundary _ (closedUp l x hx) top
    change face (finite x) l = 0
    rw [edge l x hx,← eq,kills]
end Resolution
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar
