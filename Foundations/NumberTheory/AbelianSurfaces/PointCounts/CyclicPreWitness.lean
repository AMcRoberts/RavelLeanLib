import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicPreselect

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
namespace Preselect

variable (F : Finset LocalHecke.Prime)

def clean (x : List Addr) := (primes x).Nodup ∧ ∀ p ∈ primes x, p ∉ F

/-- Argument support for the row correction. The equations themselves can
use any prime or degree, independently of the primes in the argument. -/
inductive Target (F : Finset P) (S : Finset P) : G → Prop
  | path (x : List (Address n S)) (ok : clean F x) : Target F S (endAtPath x)
  | child (x : List (Address n S)) (r t : HeckeConstraint n S)
      (hr : r.j = 1) (ht : t.j = n-1) (same : r.p = t.p)
      (s : r.Sheet) (a : t.Sheet) (ok : clean F (⟨r,s⟩::x)) :
      Target F S (endAtPath x * point r s * point t a)
  | back {y} (r t : HeckeConstraint n S) (s : r.Sheet) (a : t.Sheet)
      (prev : Target F S y) (hit : returnsTo r t s a) :
      Target F S (y * point r s * point t a)
  | move {y z} (prev : Target F S y) (shift : z ∈ orbitAt w S y) : Target F S z

variable (hw : w ∈ S) (e : ℕ → Sites n) (ρ : Reader) (α : P → Fin n → ℂ)

theorem path_words (hw : w ∈ S) (h : Joint w F e S)
    (root : ∀ ts : List Rows, rawWord ts (ρ.field fun m => stage w (e m)) 1 = profile α ts)
    (x : List Addr) (ok : clean F x) (ts : List Rows) :
    let f := ρ.field fun m => stage w (e m)
    rawWord ts f (endAtPath x) = profile α ts * f (endAtPath x) := by
  intro f
  induction x generalizing ts with
  | nil =>
    have one : f 1 = 1 := root []
    rw [endAtPath,one,mul_one]
    exact root ts
  | cons a x ih =>
    obtain ⟨r,s⟩ := a
    have nd : (r.p :: primes x).Nodup := ok.1
    have away : r.p ∉ F := ok.2 r.p List.mem_cons_self
    have old : clean F x := ⟨(List.nodup_cons.mp nd).2,fun p hp => ok.2 p (List.mem_cons_of_mem _ hp)⟩
    have step (u : List Rows) :
        rawWord u f (endAtPath x * point r s) =
          (r.expected α * profile α u * f (endAtPath x)) / r.degree :=
      (first_value w hw h ρ r away x nd s u).trans
        (congrArg (· / (r.degree : ℂ)) (ih old (r::u)))
    have base : f (endAtPath x * point r s) =
        (r.expected α * 1 * f (endAtPath x)) / r.degree := step []
    rw [endAtPath,step,base,mul_one,← mul_div_assoc,← mul_assoc (profile α ts),
      mul_comm (profile α ts)]

theorem target_words (hw : w ∈ S) (hn : 1 < n) (h : Joint w F e S)
    (root : ∀ ts : List Rows, rawWord ts (ρ.field fun m => stage w (e m)) 1 = profile α ts)
    (y : G) (target : Target (n:=n) w F S y) (ts : List Rows) :
    let f := ρ.field fun m => stage w (e m)
    rawWord ts f y = profile α ts * f y := by
  intro f
  induction target with
  | path x ok => exact path_words w F e ρ α hw h root x ok ts
  | child x r t hr ht same s a ok =>
    have nd : (r.p :: primes x).Nodup := ok.1
    have away : r.p ∉ F := ok.2 r.p List.mem_cons_self
    have old : clean F x := ⟨(List.nodup_cons.mp nd).2,fun p hp => ok.2 p (List.mem_cons_of_mem _ hp)⟩
    have prev (u : List Rows) : rawWord u f (endAtPath x) = profile α u * f (endAtPath x) :=
      path_words w F e ρ α hw h root x old _
    by_cases hit : returnsTo r t s a
    · have back (u : List Rows) : rawWord u f (endAtPath x * point r s * point t a) =
          rawWord u f (endAtPath x) := return_read w hw e ρ r t s a hit u _
      rw [back,show f (endAtPath x * point r s * point t a) = f (endAtPath x) from back [],prev]
    have step (u : List Rows) : rawWord u f (endAtPath x * point r s * point t a) =
        profile α u * ((r.expected α * t.expected α * f (endAtPath x) / r.degree -
          f (endAtPath x)) / ((t.degree-1 : ℕ) : ℂ)) := by
      refine (outside_value w hw hn h ρ r t hr ht same away x nd s a hit u).trans ?_
      change (rawWord (r::t::u) f _ / _ - rawWord u f _) / _ = _
      rw [prev,prev]
      change (r.expected α * (t.expected α * profile α u) * f _ / _ - _ ) / _ = _
      rw [← mul_div_assoc,mul_sub,← mul_div_assoc,← mul_assoc (profile α u),
        ← mul_assoc (profile α u),mul_comm (profile α u) (r.expected α),
        mul_assoc (r.expected α) (profile α u),mul_comm (profile α u) (t.expected α)]
    have base := step []
    rw [show profile α ([] : List Rows) = 1 from rfl,one_mul] at base
    exact (step ts).trans (congrArg (profile α ts * ·) base.symm)
  | @back y r t s a _ hit ih =>
    have back (u : List Rows) : rawWord u f (y * point r s * point t a) =
        rawWord u f y := return_read w hw e ρ r t s a hit u _
    rw [back,show f (y * point r s * point t a) = f y from back [],ih]
  | @move y z _ shift ih =>
    have move (u : List Rows) : rawWord u f z = rawWord u f y := by
      unfold f
      rw [read_word,read_word]
      exact congrArg ρ.L (funext fun m => word_orbit w hw _ u _ _ shift)
    rw [move,show f z = f y from move [],ih]

#print axioms target_words
end Preselect
end Individual
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut
