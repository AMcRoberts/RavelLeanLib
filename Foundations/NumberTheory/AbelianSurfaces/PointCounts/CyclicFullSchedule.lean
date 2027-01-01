import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicSharedHistory

namespace Foundations.NumberTheory.AbelianSurfaces.CyclicCut
open LocalHecke Matrix PointCounts.GlobalGLn PointCounts.GLOrbitTransport
open PointCounts.GlobalGLn.Challenge ATG ATG.Phase Scalar.Places Scalar.Betti
open NumberField RamanujanBound.Statement Foundations.Logic.Survival
open scoped Classical NumberField.AdeleRing
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
variable {n : ℕ} [NeZero n] (w : LocalHecke.Prime) {S : Finset LocalHecke.Prime}
local notation "Rows" => HeckeConstraint n S
local notation "G" => GL (Fin n) 𝔸[ℚ]
local notation "Steps" => List (CentralStep n S)
local notation "Addr" => Address n S
open Filter Topology
open private archEmbed arch_archEmbed finite_archEmbed finiteEmbed finite_finiteEmbed
  arch_finiteEmbed finiteEmbed_mul continuous_archEmbed continuous_finiteEmbed
  from Foundations.NumberTheory.AbelianSurfaces.PointCounts.GLOrbitTransport

local notation "A" => GL (Fin n) ℝ
local notation "K" => integralLevelGL n


open private secondCountableAdele from Foundations.NumberTheory.AbelianSurfaces.PointCounts.GLOrbitTransport
namespace Individual
local notation "P" => LocalHecke.Prime

attribute [local instance] routeFinite

namespace Shared

variable (ys : ℕ → GL (Fin n) 𝔸[ℚ])

def frames (m : ℕ) : Finset A :=
  insert (frameIndex (1:G)) ((Finset.range (m+1)).image (fun i => frameIndex (ys i)))

def full (S : Finset P) (m : ℕ) : Window n S :=
  ⟨frames ys m,blocks n S m,(active n S m).image canon⟩

omit [NeZero n] in
theorem frames_mono : Monotone (frames ys) := by
  intro i j le
  unfold frames
  apply Finset.insert_subset_insert
  exact Finset.image_mono _ (Finset.range_mono (Nat.succ_le_succ le))

omit [NeZero n] in
theorem visits (i : ℕ) : ys i ∈ frameOrbit (frames ys i) :=
  index_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr
    ⟨i,Finset.mem_range.mpr (Nat.lt_succ_self _),rfl⟩))

omit [NeZero n] in
theorem walk_site (ts : List Rows) (b : Route ts) (z : G) :
    z * walk ts b ∈ sites z ts := by
  induction ts generalizing z with
  | nil => rw [walk,sites,mul_one]; exact Finset.mem_singleton_self _
  | cons r ts ih =>
    let _ := localSheetsGLFintype r.p n r.j r.hj
    change z * (point r b.1 * walk ts b.2) ∈ _
    rw [← mul_assoc,sites]
    exact Finset.mem_biUnion.mpr ⟨b.1,Finset.mem_univ _,ih b.2 _⟩

omit [NeZero n] in
theorem site_walk (ts : List Rows) (z x : G) (hx : x ∈ sites z ts) :
    ∃ b : Route ts, x = z * walk ts b := by
  induction ts generalizing z with
  | nil =>
    exact ⟨(),by rw [sites,Finset.mem_singleton] at hx; rw [walk,mul_one,hx]⟩
  | cons r ts ih =>
    rw [sites] at hx
    obtain ⟨s,_,e⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨b,h⟩ := ih _ e
    refine ⟨(s,b),?_⟩
    change x = z * (point r s * walk ts b)
    rw [← mul_assoc]
    exact h

variable (c : ℕ → Sites n) (ρ : Reader) (hw : w ∈ S)
variable (b : Tower w (full ys S) c ρ hw)

theorem all_coordinates (i : ℕ) (ts : List Rows) :
    ∃ k, ∀ m ≥ k, ∀ y ∈ frameOrbit (frames ys i),
      ∀ a : Route ts, (stage w (b.val m).val).val (y * walk ts a) =
        ρ.field (fun l => stage w (c l)) (y * walk ts a) := by
  obtain ⟨k,hk⟩ := covers_sites ts
  refine ⟨max i k,fun m hm y hy a => ?_⟩
  obtain ⟨im,km⟩ := max_le_iff.mp hm
  have mem := walk_site ts a 1
  rw [one_mul] at mem
  obtain ⟨u,hu,h⟩ := Finset.mem_biUnion.mp (hk m km _ mem)
  obtain ⟨d,hd⟩ := site_walk u _ _ h
  rw [one_mul] at hd
  rw [hd]
  exact atRoute w (full ys S) c ρ hw b m m (Nat.le_succ m) y
    (expand_frames (frames_mono ys im) hy) u (Finset.mem_union_left _ hu) d

theorem all_words (i : ℕ) (ts : List Rows) :
    ∃ k, ∀ m ≥ k, ∀ y ∈ frameOrbit (frames ys i),
      (word ts (stage w (b.val m).val)).val y =
        rawWord ts (ρ.field (fun l => stage w (c l))) y := by
  obtain ⟨k,h⟩ := all_coordinates w ys c ρ hw b i ts
  refine ⟨k,fun m hm y hy => ?_⟩
  rw [← trace_stage,traceAt,← exact_filter]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun a _ => h m hm y hy a

theorem reread (σ : Reader) (i : ℕ) (y : G) (hy : y ∈ frameOrbit (frames ys i))
    (ts : List Rows) :
    rawWord ts (σ.field fun m => stage w (b.val m).val) y =
      rawWord ts (ρ.field fun m => stage w (c m)) y := by
  obtain ⟨k,h⟩ := all_words w ys c ρ hw b i ts
  rw [read_word]
  exact (σ.agrees (y:=fun _ => rawWord ts (ρ.field fun m => stage w (c m)) y)
    k (fun m hm => h m hm y hy)).trans (σ.constant _)

theorem residual_exact (α : P → Fin n → ℂ) (i : ℕ) (q : Rows) :
    ∃ k, ∀ m ≥ k, ∀ y ∈ frameOrbit (frames ys i),
      (residual w q (q.expected α) (b.val m).val).val y =
        rowValue α (ρ.field fun l => stage w (c l)) q y := by
  obtain ⟨k,h⟩ := all_words w ys c ρ hw b i [q]
  obtain ⟨l,base⟩ := all_words w ys c ρ hw b i []
  refine ⟨max k l,fun m hm y hy => ?_⟩
  obtain ⟨km,lm⟩ := max_le_iff.mp hm
  rw [residual_apply,rowValue,traceAt,exact_filter,h m km y hy]
  exact congrArg (fun v => _ - q.expected α * v) (base m lm y hy)

#print axioms residual_exact
#print axioms reread
end Shared
end Individual
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut
