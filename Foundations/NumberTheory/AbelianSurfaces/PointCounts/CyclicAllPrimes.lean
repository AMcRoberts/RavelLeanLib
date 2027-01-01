import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicJointRead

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

/-- Both child indices, the row, the prime and the continuation are
quantified after the common sites, reader and field. -/
theorem all_primes (hw : w ∈ S) (hn : 1 < n) :
    ∃ (α : P → Fin n → ℂ) (j : Pair n S), ∀ v : ℂ,
      ∃ e : ℕ → Sites n, Joint w j.used e S ∧ ∀ ρ : Reader,
        let f := ρ.field fun m => stage w (e m)
        f 1 = 1 ∧ f j.y - f j.z = v ∧ IsCuspidal f ∧
        (∀ γ g, f (ratAdele n γ * g) = f g) ∧
        (∀ p ∉ S, IsUnramified p f) ∧
        (∀ g, Continuous (fun b : FiniteGL n => f (atFinite g b))) ∧
        (∀ q : Rows, q.j = n → ∀ g, equation f α q g) ∧
        (∀ ts : List Rows, rawWord ts f 1 = profile α ts) ∧
        ∀ r t : Rows, r.j = 1 → t.j = n-1 → r.p = t.p → r.p ∉ j.used →
        ∀ (s : r.Sheet) (a : t.Sheet), ∀ g ∈ orbitAt w S (point r s * point t a),
          f g = (if returnsTo r t s a then 1 else (r.expected α * t.expected α / r.degree - 1) /
            ((t.degree - 1 : ℕ) : ℂ)) ∧
          (∀ ts : List Rows, rawWord ts f g = profile α ts * f g) ∧
          ∀ q : Rows, equation f α q g := by
  obtain ⟨α,j,build⟩ := joint_history w hw hn
  refine ⟨α,j,fun v => ?_⟩
  obtain ⟨e,h,_,_,_,read⟩ := build v
  refine ⟨e,h,fun ρ => ?_⟩
  intro f
  obtain ⟨one,contrast,cus,left,unr,fc,root,top⟩ := read ρ
  refine ⟨one,contrast,cus,left,unr,fc,top,root,?_⟩
  intro r t hr ht same away s a g hg
  let value : ℂ := if returnsTo r t s a then 1 else
    (r.expected α * t.expected α / r.degree - 1) / ((t.degree-1 : ℕ) : ℂ)
  have all (ts : List Rows) : rawWord ts f g = profile α ts * value := by
    have moved : rawWord ts f g = rawWord ts f (1 * point r s * point t a) := by
      rw [one_mul]
      unfold f
      rw [read_word,read_word]
      exact congrArg ρ.L (funext fun m => word_orbit w hw _ ts _ _ hg)
    rw [moved]
    unfold value
    split
    · rename_i hit
      rw [mul_one]
      exact (return_read w hw e ρ r t s a hit ts 1).trans (root ts)
    rename_i miss
    have step := outside_value w hw hn h ρ r t hr ht same away [] (by simp [primes]) s a miss ts
    refine step.trans ?_
    change (rawWord (r::t::ts) f 1 / _ - rawWord ts f 1) / _ = _
    rw [show rawWord (r::t::ts) f 1 = _ from root _,show rawWord ts f 1 = _ from root _]
    change ((r.expected α * (t.expected α * profile α ts)) / _ - profile α ts) / _ = _
    rw [← mul_div_assoc,mul_sub,mul_one,← mul_div_assoc,← mul_assoc,mul_comm _ (profile α ts)]
  have actual : f g = value := (all []).trans (one_mul value)
  refine ⟨actual,fun ts => (all ts).trans (congrArg (profile α ts * ·) actual.symm),fun q => ?_⟩
  apply (equation_of_read w hw e ρ q g α).mpr
  exact (all [q]).trans (congrArg₂ (· * ·) (mul_one (q.expected α)) actual.symm)

#print axioms all_primes
end Individual
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut
