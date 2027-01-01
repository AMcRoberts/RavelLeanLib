import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicJointContinuity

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

/-- A signed perturbation invisible on all protected paths, including
the identity and all its continuation words. -/
theorem repair_sites (hw : w ∈ S) (hn : 1 < n) (F : Finset P)
    (b : ℕ → Sites n) (nz : (stage w (b 0)).val 1 ≠ 0) (ρ : Reader) :
    ∃ e : ℕ → Sites n, (∀ m, Protect w S F (b m) (e m)) ∧
      ∀ T : Finset P, ¬ CommonOutside S T (ρ.field fun m => stage w (e m)) := by
  let f := ρ.field fun m => stage w (b m)
  by_cases ok : ∀ T : Finset P, ¬ CommonOutside S T f
  · exact ⟨b,fun _ _ _ _ _ => rfl,ok⟩
  obtain ⟨T,hT⟩ := not_forall.mp ok
  have old : CommonOutside S T f := Classical.byContradiction hT
  let c := b 0
  choose d keep step using fun m => joint_cut w F (blocks n S m) hw c
  have history : Joint w F d S := by
    intro x
    obtain ⟨k,hk⟩ := path_cut x
    refine ⟨k,fun m hm g fix dg ts => ?_⟩
    rw [rotate_word w hw g dg]
    exact step m _ (hk m hm) ⟨g,fix,dg⟩ ts
  have projected := joint_common w hw hn F d history ρ
  let e := fun m => b m + (c - d m)
  have same (m : ℕ) : Protect w S F (b m) (e m) := by
    intro x nd sub ts
    unfold e
    rw [stage_add,stage_sub,map_add,map_sub,Submodule.coe_add,Submodule.coe_sub,
      Pi.add_apply,Pi.sub_apply,keep m x nd sub ts,sub_self,add_zero]
  let g := ρ.field fun m => stage w (d m)
  let new := ρ.field fun m => stage w (e m)
  have value (z : G) : new z = f z + ((stage w c).val z - g z) := by
    have eq : (fun m => (stage w (e m)).val z) =
        (fun m => (stage w (b m)).val z) +
        ((fun _ : ℕ => (stage w c).val z) - (fun m => (stage w (d m)).val z)) := by
      funext m
      simp only [e,stage_add,stage_sub,Submodule.coe_add,Submodule.coe_sub,Pi.add_apply,Pi.sub_apply]
    change ρ.L (fun m => (stage w (e m)).val z) = _
    rw [eq,map_add,map_sub,ρ.constant]
    rfl
  refine ⟨e,same,?_⟩
  intro U collapse
  have flat : CommonOutside S ((F ∪ T) ∪ U) (stage w c).val := by
    intro r t hr ht p away
    rw [Finset.mem_union,Finset.mem_union,not_or,not_or] at away
    obtain ⟨x,hx⟩ := old r t hr ht p away.1.2
    obtain ⟨y,hy⟩ := projected r t hr ht p away.1.1
    obtain ⟨z,hz⟩ := collapse r t hr ht p away.2
    refine ⟨z-x+y,fun s a ha => ?_⟩
    let u := point r s * point t a
    have read : new u = z := hz s a ha
    rw [value,show f u = x from hx s a ha,show g u = y from hy s a ha] at read
    exact (sub_eq_iff_eq_add.mp ((eq_sub_iff_add_eq.mpr
      ((add_comm _ _).trans read)) : (stage w c).val u - y = z-x))
  have idRead : ρ.field (fun _ => stage w c) = (stage w c).val :=
    funext fun z => ρ.constant _
  have reject := outside_continuity_test w hn hw ((F ∪ T) ∪ U) (fun _ => c) ρ
  dsimp only at reject
  rw [idRead] at reject
  exact reject nz flat (stage w c).property.1

omit [NeZero n] in
theorem distinct_outside (f : G → ℂ) (T : Finset P) (h : ¬ CommonOutside S T f) :
    ∃ r t : Rows, r.j = 1 ∧ t.j = n-1 ∧ r.p = t.p ∧ r.p ∉ T ∧
    ∃ (s b : r.Sheet) (a d : t.Sheet), ¬ returnsTo r t s a ∧ ¬ returnsTo r t b d ∧
      f (point r s * point t a) ≠ f (point r b * point t d) := by
  by_contra no
  apply h
  intro r t hr ht p away
  by_cases live : ∃ (s : r.Sheet) (a : t.Sheet), ¬ returnsTo r t s a
  · obtain ⟨b,d,hd⟩ := live
    refine ⟨f (point r b * point t d),fun s a ha => ?_⟩
    exact Classical.byContradiction fun ne => no ⟨r,t,hr,ht,p,away,s,b,a,d,ha,hd,ne⟩
  exact ⟨0,fun s a miss => (live ⟨s,a,miss⟩).elim⟩

#print axioms repair_sites
end Individual
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut
