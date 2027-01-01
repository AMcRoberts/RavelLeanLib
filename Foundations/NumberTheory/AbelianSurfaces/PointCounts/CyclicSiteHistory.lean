import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicIndividualHistory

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

/-- Keep linear combinations inside the very same sampling space. -/
theorem combine {ι : Type} (c : ι → Sites n) (d : ι →₀ ℂ) (g : G) :
    (stage w (d.sum fun i a => a • c i)).val g =
      d.sum fun i a => a * (stage w (c i)).val g := by
  let L := Finsupp.linearCombination ℂ (fun z : G => (source w n).val (g * normal w z))
  have eq (b : Sites n) : (stage w b).val g = L b := by
    rw [stage,blend_eval]
    rfl
  simp only [eq,Finsupp.sum,map_sum,map_smul,smul_eq_mul]

/-- Choose a single finitely supported coefficient vector at each cut.
It is a linear combination of sites from the prescribed history after
any requested depth, simultaneously for all integral frame coordinates. -/
theorem resample (c : ℕ → Sites n) (ρ : Reader) (U : Finset A) (k : ℕ) :
    let f := ρ.field (fun m => stage w (c m))
    ∃ d : Sites n,
      (∃ a : {m : ℕ // k ≤ m} →₀ ℂ, d = a.sum fun i z => z • c i.val) ∧
      (stage w d).val 1 = f 1 ∧ ∀ g ∈ frameOrbit U, (stage w d).val g = f g := by
  intro f
  obtain ⟨D,cover⟩ := endpoint_cover w (1:G)
  let E := insert (1:G) ((U ×ˢ D).image fun z => framePoint z.1 z.2 * 1)
  let φ := fun m => stage w (c m)
  obtain ⟨a,h⟩ := ρ.window φ k E
  let d := a.sum fun i z => z • c i.val
  have hit (g : G) (hg : g ∈ E) : (stage w d).val g = f g :=
    (combine w (fun i : {m : ℕ // k ≤ m} => c i.val) a g).trans (h g hg)
  refine ⟨d,⟨a,rfl⟩,hit 1 (Finset.mem_insert_self _ _),?_⟩
  intro g hg
  obtain ⟨b,hb,t,ht,u,γ,rfl⟩ := hg
  obtain ⟨v,hv,e⟩ := cover u
  have shift (l : Sites n) :
      (stage w l).val (ratAdele n γ * framePoint (b * GeneralLinearGroup.scalar (Fin n) t) u) =
        (stage w l).val (framePoint b v * 1) := by
    simpa only [mul_one] using endpoint_read w (stage w l) (smooth_stage w l)
      (scale_stage w l) 1 b u v e t ht γ
  rw [shift,hit _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr
    ⟨(b,v),Finset.mem_product.mpr ⟨hb,hv⟩,rfl⟩))]
  exact congrArg ρ.L (funext fun m => (shift (c m)).symm)

/-- Every individual sheet is read from the same finite linear combination
at a cut. No summation over sheets enters the coefficients. -/
theorem surviving_sites (hw : w ∈ S) :
    ∃ (α : LocalHecke.Prime → Fin n → ℂ) (c : ℕ → Sites n) (ρ : Reader)
      (d : Finset A → Sites n),
      let f := ρ.field (fun m => stage w (c m))
      f 1 = 1 ∧ IsCuspidal f ∧
      (∀ rs : List Rows, rawWord rs f 1 = profile α rs) ∧
      (∀ U : Finset A, (∃ a : {m : ℕ // U.card ≤ m} →₀ ℂ, d U = a.sum fun i z => z • c i.val) ∧
        IsCuspForm (stage w (d U)).val ∧ (stage w (d U)).val 1 = 1 ∧
        ∀ g ∈ frameOrbit U, (stage w (d U)).val g = f g) ∧
      (∀ g : G, ∀ rs : List Rows, ∀ U, framesFor g rs ⊆ U →
        (∀ y ∈ sites g rs, (stage w (d U)).val y = f y) ∧
        (word rs (stage w (d U))).val g = rawWord rs f g) ∧
      (∀ rs : List Rows, ∀ U, framesFor 1 rs ⊆ U →
        probe w (d U) (node w rs) = profile α rs) := by
  obtain ⟨α,f,⟨c,ρ,rfl⟩,one,_,cus,_,_,_,all,_⟩ := field_exists (n:=n) w hw
  choose d coeff norm live using (fun U : Finset A => resample w c ρ U U.card)
  let f := ρ.field (fun m => stage w (c m))
  have atWord (g : G) (rs : List Rows) (U) (h : framesFor g rs ⊆ U) :
      (∀ y ∈ sites g rs, (stage w (d U)).val y = f y) ∧
      (word rs (stage w (d U))).val g = rawWord rs f g := by
    have exactAt (y) (hy : y ∈ sites g rs) : (stage w (d U)).val y = f y :=
      live U y (index_mem (h (Finset.mem_image_of_mem _ hy)))
    exact ⟨exactAt,sites_agree _ _ _ _ exactAt⟩
  refine ⟨α,c,ρ,d,one,cus,all,?_,atWord,?_⟩
  · intro U
    obtain ⟨co,bd,left,z⟩ := (stage w (d U)).property
    have h := (norm U).trans one
    exact ⟨coeff U,⟨fun eq => one_ne_zero (h.symm.trans (congrFun eq 1)),co,bd,left,z⟩,h,live U⟩
  intro rs U h
  exact (total w hw (d U) rs).symm.trans ((atWord 1 rs U h).2.trans (all rs))

#print axioms surviving_sites
end Individual
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut
