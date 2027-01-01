import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicReturnSplit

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

/-- The same branch admits any number of central returns and frame changes. -/
inductive Reached (w : P) (i : ℕ → Pair n S) : G → Prop
  | start (take : ℕ → Bool) (k : ℕ) : Reached w i (endAtPath (branch i take k))
  | move {g z : G} : Reached w i g → z ∈ orbitAt w S g → Reached w i z
  | back {g : G} (r t : Rows) (s : r.Sheet) (j : t.Sheet) :
      Reached w i g → returnsTo r t s j → Reached w i (g * point r s * point t j)

theorem equation_of_read (hw : w ∈ S) (c : ℕ → Sites n) (ρ : Reader) (r : Rows)
    (g : G) (α : P → Fin n → ℂ) :
    let f := ρ.field fun m => stage w (c m)
    equation f α r g ↔ rawWord [r] f g = r.expected α * f g := by
  intro f
  let _ := localSheetsGLFintype r.p n r.j r.hj
  let F := fun a : LocalGL r.p n => f (g * matrixAt r.p a)
  have right (a b : LocalGL r.p n) (hb : b ∈ glK r.p n) : F (a*b) = F a := by
    have ur : IsUnramified r.p f :=
      ρ.unramified _ _ (fun m => blend_unramified w hw (c m) r.p r.hp)
    unfold F
    rw [map_mul,← mul_assoc,ur _ (by rw [compact_eq]; exact hb)]
  rw [equation,compact_eq,uniformizer_eq _ n r.ϖ r.hϖ r.j,orbit_sum _ _ F right,rawWord_cons]
  rfl

theorem repeated_laws (hw : w ∈ S) (hn : 1 < n) :
    ∃ (α : P → Fin n → ℂ) (j : Pair n S), ∀ v : ℂ,
      ∃ (i : ℕ → Pair n S) (e : ℕ → Sites n),
      Function.Injective (fun m => (i m).row.p) ∧
      ∀ ρ : Reader, let f := ρ.field fun m => stage w (e m)
        f 1 = 1 ∧ f j.y - f j.z = v ∧ IsCuspidal f ∧
        (∀ γ g, f (ratAdele n γ * g) = f g) ∧
        (∀ p ∉ S, IsUnramified p f) ∧
        (∀ g, Continuous (fun b : FiniteGL n => f (atFinite g b))) ∧
        (∀ q : Rows, q.j = n → ∀ g, equation f α q g) ∧
        ∀ g, Reached w i g →
          (∀ q : Rows, equation f α q g) ∧
          (∀ ts : List Rows, rawWord ts f g = profile α ts * f g) ∧
          ∀ r t : Rows, r.j = 1 → t.j = n-1 → r.p = t.p →
            ∀ ts : List Rows, outside r t ts f g =
              (r.expected α * t.expected α - (r.degree : ℂ)) * rawWord ts f g := by
  obtain ⟨α,j,build⟩ := branch_laws w hw hn
  refine ⟨α,j,fun v => ?_⟩
  obtain ⟨i,e,inj,_,_,read⟩ := build v
  refine ⟨i,e,inj,fun ρ => ?_⟩
  intro f
  obtain ⟨one,contrast,cusp,left,good,fin,_,top,_,words⟩ := read ρ
  have full (g : G) (hg : Reached w i g) (ts : List Rows) :
      rawWord ts f g = profile α ts * f g := by
    induction hg with
    | start take k => exact words take k _ (orbit_self w S _) ts
    | @move a b h moved ih =>
      have shift (xs : List Rows) : rawWord xs f b = rawWord xs f a := by
        unfold f
        rw [read_word,read_word]
        exact congrArg ρ.L (funext fun m => word_orbit w hw (e m) xs a b moved)
      rw [shift ts,show f b = f a from shift []]
      exact ih
    | @back a r t s l h hit ih =>
      have shift (xs : List Rows) : rawWord xs f (a * point r s * point t l) =
          rawWord xs f a := return_read w hw e ρ r t s l hit xs a
      rw [shift ts,show f (a * point r s * point t l) = f a from shift []]
      exact ih
  refine ⟨one,contrast,cusp,left,good,fin,top,fun g hg => ⟨?_,full g hg,?_⟩⟩
  · intro q
    apply (equation_of_read w hw e ρ q g α).mpr
    exact (full g hg [q]).trans (congrArg (· * f g) (mul_one (q.expected α)))
  intro r t hr ht same ts
  have eq : outside r t ts f g = rawWord (r::t::ts) f g -
      (r.degree : ℂ) * rawWord ts f g := split_return w hw e ρ r t hr ht same ts g
  rw [eq,full g hg (r::t::ts),full g hg ts,sub_mul]
  change (r.expected α * (t.expected α * profile α ts)) * f g - _ = _
  simp only [mul_assoc]

#print axioms repeated_laws
end Individual
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut
