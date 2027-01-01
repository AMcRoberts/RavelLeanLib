import Foundations.NumberTheory.AbelianSurfaces.PointCounts.HeckeCoincidence
import Foundations.NumberTheory.AbelianSurfaces.PointCounts.SurfaceWeight
import Foundations.NumberTheory.AbelianSurfaces.Scalar.SiegelThetaSection

/-! Normalize in the space of analytic sections. One existing section supplies
a nonzero evaluation. The kernel of evaluation retains the full ambient space
of variations at the mark, independent of the reference section's orbit. -/
namespace Foundations.NumberTheory.AbelianSurfaces.PointCounts.ContinuousMark
open Scalar Scalar.Betti Scalar.Cusp Scalar.Discrete Scalar.ArithmeticDiagram ATG
open Foundations.Logic.Survival Filter Topology
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

local notation "K" => principalFour
local instance sheets (g : FiniteG) : Fintype (Sheets K g) :=
  @Fintype.ofFinite _ (four_sheets g)

abbrev Space := ↥(analyticSections K)

def atMark (x y : ℝ) : Space →ₗ[ℂ] ℂ where
  toFun f := f.val.val (point (origin x y)) 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem scale_pair {x y : ℝ} (h : IndependentPair x y) {q : ℚ} (nz : q ≠ 0) :
    IndependentPair ((q:ℝ)*x) ((q:ℝ)*y) := by
  intro a b c e
  have eq : ((a*q:ℚ):ℝ)*x + ((b*q:ℚ):ℝ)*y = c := by
    rw [Rat.cast_mul,Rat.cast_mul,mul_assoc,mul_assoc]
    exact e
  obtain ⟨a0,b0,c0⟩ := h _ _ _ eq
  exact ⟨(mul_eq_zero.mp a0).resolve_right nz,(mul_eq_zero.mp b0).resolve_right nz,c0⟩

theorem normalized : ∃ (x y : ℝ) (f : Space), IndependentPair x y ∧ atMark x y f = 1 := by
  obtain ⟨_,_,_,g,value,_⟩ := principalFour_section
  obtain ⟨x,y,indep⟩ := exists_pair
  have base : origin 0 0 = 1 := by
    have unit : upper (0:ℚ) 0 = 1 := by
      apply mul_left_cancel (a := upper (0:ℚ) 0)
      rw [upper_add,zero_add,mul_one]
    simpa only [Rat.cast_zero,unit,map_one] using origin_rat 0 0
  let v (t : ℝ) := atMark (t*x) (t*y) g
  have cont : Continuous v :=
    (analytic_cont K g 1).comp (origin_cont.comp
      ((continuous_id.mul continuous_const).prodMk (continuous_id.mul continuous_const)))
  have start : v 0 ≠ 0 := by
    change adelic K g.val (origin (0*x) (0*y),1) ≠ 0
    rw [zero_mul,zero_mul,base,value]
    exact siegelTheta4_I_ne_zero
  have hits : {q : ℝ | v q ≠ 0} ∈ 𝓝[>] (0:ℝ) :=
    mem_nhdsWithin_of_mem_nhds ((isOpen_ne_fun cont continuous_const).mem_nhds start)
  obtain ⟨b,hb,all⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hits
  obtain ⟨q,pos,lt⟩ := exists_rat_btwn (show (0:ℝ) < b from hb)
  have nz : q ≠ 0 := by exact_mod_cast pos.ne'
  have hit : v q ≠ 0 := all ⟨pos,lt⟩
  refine ⟨q*x,q*y,(v q)⁻¹ • g,scale_pair indep nz,?_⟩
  rw [map_smul,smul_eq_mul]
  exact inv_mul_cancel₀ hit

theorem screened_read (f : Space) (x y : ℝ) (b : FiniteG) (k : ℕ) :
    (HeckeCoincidence.screen K (k+1) b).map
      (fun i => f.val.val (point (origin x y)) (position K i)) =
      some (f.val.val (point (origin x y)) b) := by
  rw [HeckeCoincidence.screen_succ,Option.map_some]
  obtain ⟨u,eq⟩ := HeckeCoincidence.index_at K b
  exact congrArg some ((f.val.property.2.1 _ _ u.val u.property).symm.trans
    (congrArg (f.val.val (point (origin x y))) eq.symm))

theorem continuous_family :
    ∃ (x y : ℝ) (f : Space), IndependentPair x y ∧
      (∀ g : Space, atMark x y g = 1 ↔ ∃! u : LinearMap.ker (atMark x y), g = f + u.val) ∧
      ∀ u : LinearMap.ker (atMark x y),
        let g := f + u.val
        atMark x y g = 1 ∧ Continuous (adelic K g.val) ∧ adelic K g.val ≠ 0 ∧
        (∀ t : FiniteG, Continuous (adelic K (sectionHecke K t g.val))) ∧
        ∃ i : PointCounts.Slot K,
          (∀ n ≥ cellIndex K four_open i.1, ∀ k,
            i ∈ HeckeCoincidence.filteredWindow K four_open n (k+1)) ∧
          variation K g.val (point (origin x y)) (position K i) ≠ 0 := by
  obtain ⟨x,y,f,indep,one⟩ := normalized
  have norm (u : LinearMap.ker (atMark x y)) : atMark x y (f + u.val) = 1 := by
    rw [map_add,one,LinearMap.mem_ker.mp u.property,add_zero]
  refine ⟨x,y,f,indep,fun g => ⟨fun h => ?_,?_⟩,fun u => ?_⟩
  · have zero : g-f ∈ LinearMap.ker (atMark x y) := by
      rw [LinearMap.mem_ker,_root_.map_sub (atMark x y) g f,h,one,sub_self]
    refine ⟨⟨g-f,zero⟩,(add_sub_cancel f g).symm,?_⟩
    intro w hw
    apply Subtype.ext
    change w.val = g-f
    rw [hw]; exact (add_sub_cancel_left f w.val).symm
  · rintro ⟨u,rfl,_⟩
    exact norm u
  intro g
  have oneG : atMark x y g = 1 := norm u
  have live : adelic K g.val ≠ 0 := by
    intro zero
    have eq := congrFun zero (origin x y,1)
    exact one_ne_zero (oneG.symm.trans eq)
  obtain ⟨i,mem,ne⟩ := variation_required K four_open g x y oneG
  refine ⟨oneG,adelic_cont K g four_open,live,fun t =>
    adelic_cont K (analyticHecke K t g) four_open,i,?_,ne⟩
  intro n hn k
  rw [HeckeCoincidence.all_levels]
  exact mem n hn

#print axioms continuous_family
end
end Foundations.NumberTheory.AbelianSurfaces.PointCounts.ContinuousMark
