import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicDigitTable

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

/-- A column of the table is a right translate, indexed before evaluation. -/
def columns (W : Finset (List Rows)) (Q : Finset Rows) : Finset G :=
  insert 1 ((W ∪ Q.image (fun r => [r])).biUnion fun ts =>
    Finset.univ.image (walk ts))

def traceAt (v : G → ℂ) (ts : List Rows) (y : G) : ℂ :=
  ∑ a : Route ts, ∑ b : Route ts with accepted ts a b, v (y * walk ts b)

theorem trace_stage (ts : List Rows) (c : Sites n) (y : G) :
    traceAt (stage w c).val ts y = (word ts (stage w c)).val y := by
  rw [traceAt,exact_filter]
  induction ts generalizing y with
  | nil => rfl
  | cons r ts ih =>
    rw [rawWord_cons,word,LinearMap.comp_apply,read_sheets]
    exact Finset.sum_congr rfl fun a _ => ih _

/-- The same four-digit representatives work for every sheet length.
The carry permutation is applied before the columns are read. -/
theorem table_sites (hw : w ∈ S) (c : ℕ → Sites n) (ρ : Reader)
    (U : Finset A) (W : Finset (List Rows)) (Q : Finset Rows) (k : ℕ) :
    let f := ρ.field fun m => stage w (c m)
    ∃ d : Sites n, (∃ a : {m : ℕ // k ≤ m} →₀ ℂ, d = a.sum fun m z => z • c m.val) ∧
      (stage w d).val 1 = f 1 ∧
      ∀ x ∈ columns W Q, ∀ y ∈ frameOrbit U, (stage w d).val (y*x) = f (y*x) := by
  intro f
  obtain ⟨D,cover⟩ := digit_reps w n
  let E := insert (1:G) ((columns W Q).biUnion fun x =>
    (U ×ˢ D).image fun z => framePoint z.1 z.2 * x)
  let φ := fun m => stage w (c m)
  obtain ⟨a,h⟩ := ρ.window φ k E
  let d := a.sum fun m z => z • c m.val
  have hit (g : G) (hg : g ∈ E) : (stage w d).val g = f g :=
    (combine w (fun m : {m : ℕ // k ≤ m} => c m.val) a g).trans (h g hg)
  refine ⟨d,⟨a,rfl⟩,hit _ (Finset.mem_insert_self _ _),?_⟩
  intro x hx g hg
  obtain ⟨y,hy,t,ht,u,γ,rfl⟩ := hg
  obtain ⟨v,hv,e⟩ := cover u
  have repr : ∃ z ∈ columns W Q, ∀ b : Sites n,
      (stage w b).val (ratAdele n γ * framePoint (y * GeneralLinearGroup.scalar (Fin n) t) u * x) =
      (stage w b).val (framePoint y v * z) := by
    rcases Finset.mem_insert.mp hx with eq | hr
    · subst x
      refine ⟨1,Finset.mem_insert_self _ _,fun b => ?_⟩
      rw [mul_one,mul_one]
      exact ((stage w b).property.2.2.1 γ _).trans
        (at_frame w (S:=S) ⟨_,blend_unramified w hw b⟩ (smooth_stage w b)
          (scale_stage w b) [] y u v e t ht)
    obtain ⟨rs,hrs,hm⟩ := Finset.mem_biUnion.mp hr
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨σ,move⟩ := frame_walk w rs y u v e t ht γ
    exact ⟨walk rs (σ i),Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
      ⟨rs,hrs,Finset.mem_image.mpr ⟨σ i,Finset.mem_univ _,rfl⟩⟩),
      fun b => move i ⟨_,blend_unramified w hw b⟩ (smooth_stage w b) (scale_stage w b)⟩
  obtain ⟨z,hz,eq⟩ := repr
  rw [eq d,hit _ (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
    ⟨z,hz,Finset.mem_image.mpr ⟨(y,v),Finset.mem_product.mpr ⟨hy,hv⟩,rfl⟩⟩))]
  exact congrArg ρ.L (funext fun m => (eq (c m)).symm)

def rowValue (α : P → Fin n → ℂ) (f : G → ℂ) (q : Rows) (g : G) :=
  traceAt f [q] g - q.expected α * f g

theorem frame_table (hw : w ∈ S) (c : ℕ → Sites n) (ρ : Reader) (α : P → Fin n → ℂ)
    (U : Finset A) (W : Finset (List Rows)) (Q : Finset Rows) (k : ℕ) :
    let f := ρ.field fun m => stage w (c m)
    ∃ d : Sites n, (∃ a : {m : ℕ // k ≤ m} →₀ ℂ, d = a.sum fun m z => z • c m.val) ∧
      (stage w d).val 1 = f 1 ∧ ∀ y ∈ frameOrbit U,
      (stage w d).val y = f y ∧
      (∀ ts ∈ W, (∀ b : Route ts, (stage w d).val (y * walk ts b) = f (y * walk ts b)) ∧
        (word ts (stage w d)).val y = traceAt f ts y) ∧
      ∀ q ∈ Q, (residual w q (q.expected α) d).val y = rowValue α f q y := by
  intro f
  obtain ⟨d,h,one,hit⟩ := table_sites w hw c ρ U W Q k
  refine ⟨d,h,one,fun y hy => ?_⟩
  have root : (stage w d).val y = f y := by
    simpa only [mul_one] using hit 1 (Finset.mem_insert_self _ _) y hy
  have exactAt (ts : List Rows) (ht : ts ∈ W ∪ Q.image (fun r => [r])) :
      (∀ b : Route ts, (stage w d).val (y * walk ts b) = f (y * walk ts b)) ∧
        (word ts (stage w d)).val y = traceAt f ts y := by
    have each (b : Route ts) := hit _ (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
      ⟨ts,ht,Finset.mem_image.mpr ⟨b,Finset.mem_univ _,rfl⟩⟩)) y hy
    refine ⟨each,?_⟩
    rw [← trace_stage]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun b _ => each b
  refine ⟨root,fun ts ht => exactAt ts (Finset.mem_union_left _ ht),fun q hq => ?_⟩
  rw [residual_apply,root,(exactAt [q] (Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨q,hq,rfl⟩))).2]
  rfl

#print axioms frame_table
end Individual
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut
