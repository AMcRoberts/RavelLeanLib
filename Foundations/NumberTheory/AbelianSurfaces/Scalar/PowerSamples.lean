/- Ravel Project, various models
Spherical comparisons for the scalar branch of Modularity of abelian surfaces
over Q (dmt:identify, dac:main). The finite procedure records the actual
sample, exponent and conjugator. It does not choose a point of a dense set. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.PowerTrace
import Foundations.NumberTheory.AbelianSurfaces.Scalar.SphericalWords

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.TraceComparison
open Matrix
variable {G S : Type} [Group G]

abbrev Witness (S G : Type) := S × ℕ × G

def evaluate (f : S → G) (w : Witness S G) : G :=
  w.2.2 * f w.1 ^ w.2.1 * w.2.2⁻¹

def pool (samples : List S) (powers : List ℕ) (changes : List G) : List (Witness S G) :=
  samples.flatMap fun s => powers.flatMap fun k => changes.map fun u => (s,k,u)

omit [Group G] in
theorem mem_pool (samples : List S) (powers : List ℕ) (changes : List G)
    (s : S) (k : ℕ) (u : G) :
    (s,k,u) ∈ pool samples powers changes ↔ s ∈ samples ∧ k ∈ powers ∧ u ∈ changes := by
  simp [pool]

def locate [DecidableEq G] (f : S → G) (ws : List (Witness S G)) (x : G) :=
  ws.find? fun w => decide (evaluate f w = x)

theorem locate_sound [DecidableEq G] {f : S → G} {ws : List (Witness S G)}
    {x : G} {w : Witness S G} (hit : locate f ws x = some w) :
    w ∈ ws ∧ evaluate f w = x := by
  unfold locate at hit
  have h := List.find?_some hit
  exact ⟨List.mem_of_find?_eq_some hit, by simpa using h⟩

theorem locate_miss [DecidableEq G] (f : S → G) (ws : List (Witness S G)) (x : G) :
    locate f ws x = none ↔ ∀ w ∈ ws, evaluate f w ≠ x := by
  simp [locate,List.find?_eq_none]

/-- Give every required word its own witness, or return no table.
The dependent function in the successful result has no default row. -/
def table {I : Type} [Fintype I] [DecidableEq G] (f : S → G)
    (ws : List (Witness S G)) (x : I → G) : Option (I → Witness S G) :=
  if h : ∀ i, (locate f ws (x i)).isSome then
    some (fun i => (locate f ws (x i)).get (h i))
  else none

theorem table_spec {I : Type} [Fintype I] [DecidableEq G] {f : S → G}
    {ws : List (Witness S G)} {x : I → G} {t : I → Witness S G}
    (ok : table f ws x = some t) (i : I) : t i ∈ ws ∧ evaluate f (t i) = x i := by
  unfold table at ok
  split at ok
  · cases ok
    apply locate_sound
    exact (Option.some_get _).symm
  · contradiction

theorem table_complete {I : Type} [Fintype I] [DecidableEq G] (f : S → G)
    (ws : List (Witness S G)) (x : I → G) :
    (table f ws x).isSome = true ↔ ∀ i, ∃ w ∈ ws, evaluate f w = x i := by
  constructor
  · intro h i
    exact ⟨_,table_spec (Option.some_get h).symm i⟩
  · intro h
    have all : ∀ i, (locate f ws (x i)).isSome = true := by
      intro i
      cases e : locate f ws (x i) with
      | some => rfl
      | none =>
        obtain ⟨w,hw,he⟩ := h i
        exact False.elim ((locate_miss _ _ _ |>.mp e) w hw he)
    simp [table,all]

variable {R : Type} [CommRing R] {n : ℕ}

theorem sample_trace (ρ : G →* Matrix (Fin n) (Fin n) R) (f : S → G)
    (w : Witness S G) : (ρ (evaluate f w)).trace = ((ρ (f w.1))^w.2.1).trace := by
  unfold evaluate
  rw [map_mul,map_mul,Matrix.trace_mul_cycle,← map_mul,inv_mul_cancel,map_one,one_mul,map_pow]

theorem sample_compare [Nontrivial R] (hn : 0 < n)
    (ρ σ : G →* Matrix (Fin n) (Fin n) R) (f : S → G) (w : Witness S G)
    (eq : (ρ (f w.1)).charpoly = (σ (f w.1)).charpoly) :
    (ρ (evaluate f w)).trace = (σ (evaluate f w)).trace := by
  rw [sample_trace,sample_trace]
  exact PowerTrace.powers hn eq _

/-- The same change of basis works on all the marked elements, even
when the distinct words were supplied by unrelated prime powers. -/
theorem sampled_frame {K I J : Type} [Field K] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq G] [NeZero n]
    (ρ σ : G →* Matrix (Fin n) (Fin n) K) (a : I → G) (u : J → G)
    (size : Fintype.card I = Fintype.card (Fin n) * Fintype.card (Fin n))
    (full : (gram (ρ ∘ a)).det ≠ 0)
    (f : S → G) (ws : List (Witness S G))
    (eq : ∀ w ∈ ws, (ρ (f w.1)).charpoly = (σ (f w.1)).charpoly)
    (t : TestIndex I J → Witness S G) (ok : table f ws (testWord a u) = some t) :
    commonFrame ρ σ a u := by
  apply (tests_iff_frame ρ σ a u size full).mp
  intro i
  obtain ⟨hw,he⟩ := table_spec ok i
  rw [← he]
  exact sample_compare (NeZero.pos n) ρ σ f _ (eq _ hw)
end Foundations.NumberTheory.AbelianSurfaces.Scalar.TraceComparison
