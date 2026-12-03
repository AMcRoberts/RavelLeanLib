import Mathlib

/-!
# A finite certificate for ALL original affine history memory

Histories retain indexed edges and original count vectors. A finite per-node
basis certificate supplies actual pairs of paths for every basis vector,
checks all seed/edge discrepancies, and checks transport of every basis vector.
Its span, over any supplied coefficient ring (including integers), is then
proved equal to the span of ALL same-node history differences,
at arbitrary depth. No inverse of the incidence action or history cap is used.
-/
namespace Foundations.Substitutions.Dynamics.OriginalHistoryMemory

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {R V E I G : Type*} [Ring R] [AddCommGroup G] [Module R G]

inductive Walk (source target : E → V) : V → List E → V → Prop
  | nil (v : V) : Walk source target v [] v
  | cons (e : E) {es : List E} {v : V} : Walk source target (target e) es v →
      Walk source target (source e) (e::es) v

def run (M : G →ₗ[R] G) (digit : E → G) : List E → G → G
  | [], x => x
  | e::es, x => run M digit es (M x + digit e)

theorem Walk.append {source target : E → V} {u v w : V} {p q : List E}
    (first : Walk source target u p v) (second : Walk source target v q w) :
    Walk source target u (p++q) w := by
  induction first with
  | nil => exact second
  | cons e _ ih => exact Walk.cons e (ih second)

theorem run_append (M : G →ₗ[R] G) (digit : E → G) (p q : List E) (x : G) :
    run M digit (p++q) x = run M digit q (run M digit p x) := by
  induction p generalizing x with
  | nil => rfl
  | cons e p ih => exact ih (M x+digit e)

/-- Common indexed future choices preserve the original homogeneous memory
transport; the affine prefix digits cancel without erasing the histories. -/
theorem run_difference (M : G →ₗ[R] G) (digit : E → G) (p : List E) (x y : G) :
    run M digit p x-run M digit p y = ((M : G → G)^[p.length]) (x-y) := by
  induction p generalizing x y with
  | nil => rfl
  | cons e p ih =>
    change run M digit p (M x+digit e)-run M digit p (M y+digit e) = _
    rw [ih]
    have he : M x+digit e-(M y+digit e) = M (x-y) := by rw [map_sub]; abel
    rw [he]
    exact (Function.iterate_succ_apply (M : G → G) p.length (x-y)).symm

def synchronizedDigit (digit : E → G) (pair : E × E) : G := digit pair.1-digit pair.2

/-- Two independently indexed, equal-depth histories evolve as ONE affine
difference history. Unlike run_difference, the two edge lists may differ. -/
theorem run_synchronized (M : G →ₗ[R] G) (digit : E → G)
    (p q : List E) (sameDepth : p.length=q.length) (x y : G) :
    run M (synchronizedDigit digit) (p.zip q) (x-y)=run M digit p x-run M digit q y := by
  induction p generalizing q x y with
  | nil =>
    have hq : q=[] := List.length_eq_zero_iff.mp sameDepth.symm
    subst q
    rfl
  | cons e p ih =>
    cases q with
    | nil => simp at sameDepth
    | cons f q =>
      have hlen : p.length=q.length := by simpa using sameDepth
      have affine : M (x-y)+synchronizedDigit digit (e,f)=
          (M x+digit e)-(M y+digit f) := by
        rw [map_sub]
        unfold synchronizedDigit
        abel
      change run M (synchronizedDigit digit) (p.zip q)
        (M (x-y)+synchronizedDigit digit (e,f))=_
      rw [affine]
      exact ih q hlen (M x+digit e) (M y+digit f)

/-- A certified loop may store an unbounded counter, even though the
geometric graph has finitely many vertices. The affine increment must be
checked against the ORIGINAL action; it is not discarded as a prefix term. -/
theorem iterate_run_of_fixed_increment (M : G →ₗ[R] G) (digit : E → G)
    (p : List E) (x h : G) (increment : run M digit p x = x+h)
    (fixed : ((M : G → G)^[p.length]) h = h) (n : ℕ) :
    ((run M digit p)^[n]) x = x+n • h := by
  have shift (k : ℕ) : run M digit p (x+k • h) = x+(k+1) • h := by
    have difference := run_difference M digit p (x+k • h) x
    rw [add_sub_cancel_left] at difference
    have linear (v : G) : ((M : G → G)^[p.length]) v = (M^p.length) v := by
      simp only [Module.End.pow_apply]
    rw [linear,map_nsmul,← linear,fixed,increment] at difference
    calc
      _ = k • h+(x+h) := sub_eq_iff_eq_add.mp difference
      _ = x+(k+1) • h := by rw [succ_nsmul]; abel
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,shift]

/-- Distinct counter values are distinct actual original count states.
This proves infinitude of the count orbit, not of the geometric graph. -/
theorem iterate_run_injective_of_fixed_increment [Module ℚ G] (M : G →ₗ[R] G) (digit : E → G)
    (p : List E) (x h : G) (increment : run M digit p x = x+h)
    (fixed : ((M : G → G)^[p.length]) h = h) (nonzero : h ≠ 0) :
    Function.Injective (fun n : ℕ => ((run M digit p)^[n]) x) := by
  intro n m same
  simp only [iterate_run_of_fixed_increment M digit p x h increment fixed] at same
  have hn : (n : ℚ) • h = (m : ℚ) • h := by
    simpa only [Nat.cast_smul_eq_nsmul] using add_left_cancel same
  have eqRat : (n : ℚ) = m := (smul_left_injective ℚ nonzero) hn
  exact_mod_cast eqRat

def repeatEdges (p : List E) : ℕ → List E
  | 0 => []
  | n+1 => repeatEdges p n ++ p

theorem Walk.repeat {source target : E → V} {v : V} {p : List E}
    (loop : Walk source target v p v) (n : ℕ) :
    Walk source target v (repeatEdges p n) v := by
  induction n with
  | zero => exact Walk.nil v
  | succ n ih => exact ih.append loop

theorem run_repeatEdges (M : G →ₗ[R] G) (digit : E → G) (p : List E) (x : G) (n : ℕ) :
    run M digit (repeatEdges p n) x = ((run M digit p)^[n]) x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [repeatEdges,run_append,ih,Function.iterate_succ_apply']

theorem run_repeatEdges_infinite [Module ℚ G] (M : G →ₗ[R] G) (digit : E → G)
    (p : List E) (x h : G) (increment : run M digit p x = x+h)
    (fixed : ((M : G → G)^[p.length]) h = h) (nonzero : h ≠ 0) :
    Set.Infinite (Set.range (fun n : ℕ => run M digit (repeatEdges p n) x)) := by
  simp only [run_repeatEdges]
  exact Set.infinite_range_of_injective
    (iterate_run_injective_of_fixed_increment M digit p x h increment fixed nonzero)

def residual (M : G →ₗ[R] G) (source target : E → V) (digit : E → G)
    (base : V → G) (e : E) : G := M (base (source e)) + digit e - base (target e)

/-- The exact error recurrence. The prefix digit is not discarded by
projecting a history to its geometric node. -/
theorem error_step (M : G →ₗ[R] G) (source target : E → V) (digit : E → G)
    (base : V → G) (e : E) (x : G) :
    M x + digit e - base (target e) =
      M (x-base (source e)) + residual M source target digit base e := by
  rw [map_sub]
  unfold residual
  abel

def memory (M : G →ₗ[R] G) (source target : E → V) (digit : E → G)
    (seedNode : I → V) (seedValue : I → G) (v : V) : Submodule R G :=
  Submodule.span R {h | ∃ i j : I, ∃ p q : List E,
    Walk source target (seedNode i) p v ∧ Walk source target (seedNode j) q v ∧
      h = run M digit p (seedValue i)-run M digit q (seedValue j)}

/-- Upper certificate: seed errors, edge errors, and transport are finite
linear checks once the vertex/edge/seed alphabets and bases are finite. -/
theorem run_error_mem (M : G →ₗ[R] G) (source target : E → V) (digit : E → G)
    (base : V → G) (B : V → Submodule R G)
    (edgeError : ∀ e, residual M source target digit base e ∈ B (target e))
    (transport : ∀ e x, x ∈ B (source e) → M x ∈ B (target e))
    {u v : V} {p : List E} (path : Walk source target u p v)
    (x : G) (initial : x-base u ∈ B u) : run M digit p x - base v ∈ B v := by
  induction path generalizing x with
  | nil v => exact initial
  | cons e path ih =>
    apply ih (M x+digit e)
    rw [error_step]
    exact (B _).add_mem (transport e _ initial) (edgeError e)

theorem pow_mem_of_invariant (M : G →ₗ[R] G) (H : Submodule R G)
    (invariant : ∀ x, x ∈ H → M x ∈ H) (k : ℕ) (x : G) (member : x ∈ H) :
    (M^k) x ∈ H := by
  induction k with
  | zero => simpa using member
  | succ k ih =>
    simpa only [pow_succ',Module.End.mul_apply] using invariant _ ih

/-- Integer-lattice upper certificate with backward distances to a selected
class. Errors are transported INTO that class before taking their integer
span. This avoids saturating a rational basis or inverting original M.
The graph may be the induced ancestors of the class, with all its original
internal indexed edges; class closure is checked on the complete source graph.
-/
theorem run_error_power_mem (M : G →ₗ[R] G) (source target : E → V) (digit : E → G)
    (base : V → G) (H : Submodule R G) (distance : V → ℕ)
    (invariant : ∀ x, x ∈ H → M x ∈ H)
    (edgeDistance : ∀ e, distance (source e) ≤ distance (target e)+1)
    (edgeError : ∀ e, (M^(distance (target e))) (residual M source target digit base e) ∈ H)
    {u v : V} {es : List E} (path : Walk source target u es v)
    (x : G) (initial : (M^(distance u)) (x-base u) ∈ H) :
    (M^(distance v)) (run M digit es x-base v) ∈ H := by
  apply run_error_mem M source target digit base
    (fun w => H.comap (M^(distance w))) edgeError ?_ path x initial
  intro e y member
  change (M^(distance (target e))) (M y) ∈ H
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (edgeDistance e)
  have transported := pow_mem_of_invariant M H invariant k
    ((M^(distance (source e))) y) member
  have he : (M^(distance (target e))) (M y) =
      (M^k) ((M^(distance (source e))) y) := by
    rw [← Module.End.mul_apply,← pow_succ,hk,Nat.add_comm,pow_add,Module.End.mul_apply]
  rw [he]
  exact transported

theorem memory_le_of_errors (M : G →ₗ[R] G) (source target : E → V) (digit : E → G)
    (seedNode : I → V) (seedValue : I → G) (base : V → G) (B : V → Submodule R G)
    (seedError : ∀ i, seedValue i-base (seedNode i) ∈ B (seedNode i))
    (edgeError : ∀ e, residual M source target digit base e ∈ B (target e))
    (transport : ∀ e x, x ∈ B (source e) → M x ∈ B (target e)) (v : V) :
    memory M source target digit seedNode seedValue v ≤ B v := by
  apply Submodule.span_le.mpr
  rintro h ⟨i,j,p,q,hp,hq,rfl⟩
  have ha := run_error_mem M source target digit base B edgeError transport hp _ (seedError i)
  have hb := run_error_mem M source target digit base B edgeError transport hq _ (seedError j)
  have hs := (B v).sub_mem ha hb
  have he : (run M digit p (seedValue i)-base v) -
      (run M digit q (seedValue j)-base v) =
        run M digit p (seedValue i)-run M digit q (seedValue j) := by abel
  rw [he] at hs
  exact hs

/-- Lower certificate: each displayed generator has two explicit actual
seeded paths. No existence of a nonzero carrier is assumed. -/
theorem span_basis_le_memory (M : G →ₗ[R] G) (source target : E → V) (digit : E → G)
    (seedNode : I → V) (seedValue : I → G) (basis : V → Finset G)
    (witness : ∀ v h, h ∈ basis v → ∃ i j : I, ∃ p q : List E,
      Walk source target (seedNode i) p v ∧ Walk source target (seedNode j) q v ∧
        h = run M digit p (seedValue i)-run M digit q (seedValue j)) (v : V) :
    Submodule.span R (basis v : Set G) ≤ memory M source target digit seedNode seedValue v := by
  apply Submodule.span_le.mpr
  intro h hh
  exact Submodule.subset_span (witness v h hh)

/-- Complete finite-certificate theorem. Basis transport only needs checking
on the explicit generators; linearity supplies the whole span. -/
theorem basis_span_eq_memory (M : G →ₗ[R] G) (source target : E → V) (digit : E → G)
    (seedNode : I → V) (seedValue : I → G) (base : V → G) (basis : V → Finset G)
    (witness : ∀ v h, h ∈ basis v → ∃ i j : I, ∃ p q : List E,
      Walk source target (seedNode i) p v ∧ Walk source target (seedNode j) q v ∧
        h = run M digit p (seedValue i)-run M digit q (seedValue j))
    (seedError : ∀ i, seedValue i-base (seedNode i) ∈ Submodule.span R (basis (seedNode i) : Set G))
    (edgeError : ∀ e, residual M source target digit base e ∈ Submodule.span R (basis (target e) : Set G))
    (transport : ∀ e h, h ∈ basis (source e) → M h ∈ Submodule.span R (basis (target e) : Set G))
    (v : V) : Submodule.span R (basis v : Set G) =
      memory M source target digit seedNode seedValue v := by
  apply le_antisymm (span_basis_le_memory M source target digit seedNode seedValue basis witness v)
  apply memory_le_of_errors M source target digit seedNode seedValue base
    (fun w => Submodule.span R (basis w : Set G)) seedError edgeError
  intro e x hx
  have hsub : Submodule.span R (basis (source e) : Set G) ≤
      (Submodule.span R (basis (target e) : Set G)).comap M := by
    apply Submodule.span_le.mpr
    exact fun h hh => transport e h hh
  exact hsub hx

/-- An explicit representative at every vertex turns EACH local seed
error into two actual histories, not an invented potential discrepancy. -/
theorem seed_error_mem_memory (M : G →ₗ[R] G) (source target : E → V) (digit : E → G)
    (seedNode : I → V) (seedValue : I → G) (base : V → G)
    (repSeed : V → I) (repPath : V → List E)
    (repLegal : ∀ v, Walk source target (seedNode (repSeed v)) (repPath v) v)
    (repValue : ∀ v, run M digit (repPath v) (seedValue (repSeed v)) = base v) (i : I) :
    seedValue i-base (seedNode i) ∈ memory M source target digit seedNode seedValue (seedNode i) := by
  apply Submodule.subset_span
  refine ⟨i,repSeed (seedNode i),[],repPath (seedNode i),Walk.nil _,repLegal _,?_⟩
  rw [repValue]
  rfl

theorem edge_error_mem_memory (M : G →ₗ[R] G) (source target : E → V) (digit : E → G)
    (seedNode : I → V) (seedValue : I → G) (base : V → G)
    (repSeed : V → I) (repPath : V → List E)
    (repLegal : ∀ v, Walk source target (seedNode (repSeed v)) (repPath v) v)
    (repValue : ∀ v, run M digit (repPath v) (seedValue (repSeed v)) = base v) (e : E) :
    residual M source target digit base e ∈
      memory M source target digit seedNode seedValue (target e) := by
  apply Submodule.subset_span
  refine ⟨repSeed (source e),repSeed (target e),repPath (source e)++[e],repPath (target e),
    (repLegal _).append (Walk.cons e (Walk.nil _)),repLegal _,?_⟩
  rw [run_append, repValue, repValue]
  rfl

/-- There is no "first nonzero ORIGINAL linear memory only at infinity"
for an explicitly represented finite graph. Zero memory at ALL depths is
equivalent to checking the seed and edge residuals, with no depth cutoff.
This does not equate zero memory with coincidence. -/
theorem memory_zero_iff_local_errors_zero (M : G →ₗ[R] G) (source target : E → V) (digit : E → G)
    (seedNode : I → V) (seedValue : I → G) (base : V → G)
    (repSeed : V → I) (repPath : V → List E)
    (repLegal : ∀ v, Walk source target (seedNode (repSeed v)) (repPath v) v)
    (repValue : ∀ v, run M digit (repPath v) (seedValue (repSeed v)) = base v) :
    (∀ v, memory M source target digit seedNode seedValue v = ⊥) ↔
      (∀ i, seedValue i-base (seedNode i) = 0) ∧
      (∀ e, residual M source target digit base e = 0) := by
  constructor
  · intro zero
    constructor
    · intro i
      have hm := seed_error_mem_memory M source target digit seedNode seedValue base
        repSeed repPath repLegal repValue i
      rwa [zero, Submodule.mem_bot] at hm
    · intro e
      have hm := edge_error_mem_memory M source target digit seedNode seedValue base
        repSeed repPath repLegal repValue e
      rwa [zero, Submodule.mem_bot] at hm
  · rintro ⟨seedZero,edgeZero⟩ v
    apply le_antisymm ?_ bot_le
    apply memory_le_of_errors M source target digit seedNode seedValue base (fun _ => ⊥)
    · intro i
      rw [seedZero]
      exact Submodule.zero_mem _
    · intro e
      rw [edgeZero]
      exact Submodule.zero_mem _
    · intro e x hx
      rw [Submodule.mem_bot] at hx
      rw [hx, map_zero]
      exact Submodule.zero_mem _

end Foundations.Substitutions.Dynamics.OriginalHistoryMemory
