import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicFrameTable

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

/-- A finite matrix of simultaneous translated observations. The root
and each signed row are evaluated in the same four-digit atlas. -/
structure ReadingTable (α : P → Fin n → ℂ) (f : G → ℂ)
    (U : Finset A) (W : Finset (List Rows)) (Q : Finset Rows) where
  values : Finset ℂ
  image : ↑values = f '' frameOrbit U
  root : ∀ y ∈ frameOrbit U, f y ∈ values
  rows : Finset ℂ
  row_image : ↑rows = {z | ∃ q ∈ Q, ∃ y ∈ frameOrbit U, z = rowValue α f q y}
  entries : Finset ℂ
  cell : ∀ y ∈ frameOrbit U, ∀ ts ∈ W, ∀ b : Route ts, f (y * walk ts b) ∈ entries

omit [NeZero n] in
theorem base_frame_mem {U : Finset A} {a : A} (ha : a ∈ U) (u : K) :
    framePoint a u ∈ frameOrbit U := by
  exact ⟨a,ha,1,zero_lt_one,u,1,by rw [map_one,one_mul,map_one,mul_one]⟩

theorem read_frame (hw : w ∈ S) (c : ℕ → Sites n) (ρ : Reader)
    (a : A) (u v : K) (eq : levelFour w (v.val⁻¹ * u.val))
    (t : ℝˣ) (ht : 0 < t.val) (γ : GL (Fin n) ℚ) (ts : List Rows) :
    let f := ρ.field fun m => stage w (c m)
    rawWord ts f (ratAdele n γ * framePoint (a * GeneralLinearGroup.scalar (Fin n) t) u) =
    rawWord ts f (framePoint a v) := by
  intro f
  unfold f
  rw [read_word,read_word]
  apply congrArg ρ.L
  funext m
  rw [(word ts (stage w (c m))).property.2.2.1]
  exact at_frame w ⟨_,blend_unramified w hw (c m)⟩
    (smooth_stage w _) (scale_stage w _) ts a u v eq t ht

theorem actual_table (hw : w ∈ S) (c : ℕ → Sites n) (ρ : Reader)
    (α : P → Fin n → ℂ) (U : Finset A) (W : Finset (List Rows)) (Q : Finset Rows) :
    Nonempty (ReadingTable α (ρ.field fun m => stage w (c m)) U W Q) := by
  let f := ρ.field fun m => stage w (c m)
  obtain ⟨D,cover⟩ := digit_reps w n
  let R := (U ×ˢ D).image (fun z => framePoint z.1 z.2)
  have inside (x) (hx : x ∈ R) : x ∈ frameOrbit U := by
    obtain ⟨⟨a,v⟩,h,rfl⟩ := Finset.mem_image.mp hx
    exact base_frame_mem (Finset.mem_product.mp h).1 v
  have same (y) (hy : y ∈ frameOrbit U) :
      ∃ x ∈ R, f y = f x ∧ ∀ q : Rows, rowValue α f q y = rowValue α f q x := by
    obtain ⟨a,ha,t,ht,u,γ,rfl⟩ := hy
    obtain ⟨v,hv,eq⟩ := cover u
    have h := read_frame w hw c ρ a u v eq t ht γ
    have e : f (ratAdele n γ * framePoint (a * GeneralLinearGroup.scalar (Fin n) t) u) =
        f (framePoint a v) := h []
    refine ⟨framePoint a v,Finset.mem_image.mpr ⟨(a,v),Finset.mem_product.mpr ⟨ha,hv⟩,rfl⟩,
      e,fun q => ?_⟩
    simp only [rowValue,traceAt,exact_filter,e]
    exact congrArg (· - q.expected α * f (framePoint a v)) (h [q])
  let vals := R.image f
  let rows := (Q ×ˢ R).image fun z => rowValue α f z.1 z.2
  let cells := (R ×ˢ columns W Q).image fun z => f (z.1*z.2)
  have root (y) (hy : y ∈ frameOrbit U) : f y ∈ vals := by
    obtain ⟨x,hx,eq,_⟩ := same y hy
    exact Finset.mem_image.mpr ⟨x,hx,eq.symm⟩
  refine ⟨⟨vals,?_,root,rows,?_,cells,?_⟩⟩
  · ext z
    constructor
    · intro hz
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
      exact ⟨x,inside x hx,rfl⟩
    rintro ⟨x,hx,rfl⟩
    exact root x hx
  · ext z
    constructor
    · intro hz
      obtain ⟨⟨r,x⟩,h,rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨hr,hx⟩ := Finset.mem_product.mp h
      exact ⟨r,hr,x,inside x hx,rfl⟩
    rintro ⟨q,hq,y,hy,rfl⟩
    obtain ⟨x,hx,_,eq⟩ := same y hy
    exact Finset.mem_image.mpr ⟨(q,x),Finset.mem_product.mpr ⟨hq,hx⟩,(eq q).symm⟩
  intro y hy ts hts b
  obtain ⟨a,ha,t,ht,u,γ,rfl⟩ := hy
  obtain ⟨v,hv,e⟩ := cover u
  obtain ⟨σ,move⟩ := frame_walk w ts a u v e t ht γ
  have hbase : framePoint a v ∈ R :=
    Finset.mem_image.mpr ⟨(a,v),Finset.mem_product.mpr ⟨ha,hv⟩,rfl⟩
  have hcol : walk ts (σ b) ∈ columns W Q := Finset.mem_insert_of_mem
    (Finset.mem_biUnion.mpr ⟨ts,Finset.mem_union_left _ hts,
      Finset.mem_image.mpr ⟨σ b,Finset.mem_univ _,rfl⟩⟩)
  refine Finset.mem_image.mpr ⟨(framePoint a v,walk ts (σ b)),Finset.mem_product.mpr ⟨hbase,hcol⟩,?_⟩
  exact congrArg ρ.L (funext fun m =>
    (move b ⟨_,blend_unramified w hw (c m)⟩ (smooth_stage w _) (scale_stage w _)).symm)

#print axioms actual_table
end Individual
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut
