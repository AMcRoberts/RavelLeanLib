import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicPreZero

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

def tasks (w : P) (F : Finset P) (S : Finset P) (n m : ℕ) : Finset (HeckeConstraint n S × GL (Fin n) 𝔸[ℚ]) :=
  ((active n S m).image canon) ×ˢ ((ends (blocks n S m)).filter (Target w F S))

theorem representative (hw : w ∈ S) (g : G) (h : Target w F S g) :
    ∃ x : List Addr, Target w F S (endAtPath x) ∧
      ∀ (d : Sites n) (ts : List Rows),
        (word ts (stage w d)).val g = (word ts (stage w d)).val (endAtPath x) := by
  induction h with
  | path x ok => exact ⟨x,.path x ok,fun _ _ => rfl⟩
  | child x r t hr ht same s a ok =>
    exact ⟨⟨t,a⟩::⟨r,s⟩::x,.child x r t hr ht same s a ok,fun _ _ => rfl⟩
  | @move y z _ shift ih =>
    obtain ⟨x,hit,eq⟩ := ih
    exact ⟨x,hit,fun d ts => (word_orbit w hw d ts _ _ shift).trans (eq d ts)⟩
  | @back y r t s a _ hit ih =>
    obtain ⟨x,old,eq⟩ := ih
    refine ⟨x,old,fun d ts => ?_⟩
    obtain ⟨l,h⟩ := hit
    have ur := homogeneous_word _ (blend_unramified w hw d) ts r.p r.hp
    have inv := ur l.val (by rw [compact_eq]; exact l.property) (y * point r s * point t a)
    rw [mul_assoc y (point r s),mul_assoc y,h] at inv
    rw [mul_assoc y (point r s)]
    exact inv.symm.trans ((word_centre ts _ (blend_global w d) r.p y).trans (eq d ts))

theorem before_projection (hw : w ∈ S) (hn : 1 < n) :
    ∃ (α : P → Fin n → ℂ) (b c : ℕ → Sites n),
      (∀ m, c m = correct w F α (tasks w F S n m) (b m) ∧ Protect w S F (b m) (c m)) ∧
      (∀ m, IsCuspForm (stage w (c m)).val ∧ (stage w (c m)).val 1 = 1 ∧
        ∀ T : Finset P, ¬ CommonOutside S T (stage w (c m)).val) ∧
      (∀ ts : List Rows, ∃ k, ∀ m ≥ k, (word ts (stage w (c m))).val 1 = profile α ts) ∧
      ∀ (g : G), Target w F S g → ∀ r : Rows, ∃ k, ∀ m ≥ k,
        (residual w r (r.expected α) (c m)).val g = 0 ∧
        equation (stage w (c m)).val α r g := by
  obtain ⟨α,v,make⟩ := batch w F hw hn
  have step (m : ℕ) : ∃ b : Sites n,
      let d := correct w F α (tasks w F S n m) b
      Protect w S F b d ∧ IsCuspForm (stage w d).val ∧ (stage w d).val 1 = 1 ∧
      (∀ ts ∈ blocks n S m, (word ts (stage w d)).val 1 = profile α ts) ∧
      (∀ t ∈ tasks w F S n m, (residual w t.1 (t.1.expected α) d).val t.2 = 0 ∧
        equation (stage w d).val α t.1 t.2) ∧
      ∀ T : Finset P, ¬ CommonOutside S T (stage w d).val := by
    have valid (t) (ht : t ∈ tasks w F S n m) : Target w F S t.2 :=
      (Finset.mem_filter.mp (Finset.mem_product.mp ht).2).2
    obtain ⟨a,spec⟩ := make _ valid (blocks n S m) m
    exact ⟨a.sum (fun i z => z • v i.val),spec⟩
  choose b hb using step
  let c := fun m => correct w F α (tasks w F S n m) (b m)
  refine ⟨α,b,c,fun m => ⟨rfl,(hb m).1⟩,fun m => ⟨(hb m).2.1,(hb m).2.2.1,
    (hb m).2.2.2.2.2⟩,?_,?_⟩
  · intro ts
    obtain ⟨k,u,hu,op,eq⟩ := captures ts
    refine ⟨k,fun m hm => ?_⟩
    rw [op,eq]
    exact (hb m).2.2.2.1 u (grows hm hu)
  intro g hg r
  obtain ⟨x,hx,same⟩ := representative w F hw g hg
  obtain ⟨k,hk⟩ := path_cut x
  let l := (⟨label r,r,rfl⟩ : Set.range (label (n:=n) (S:=S)))
  have labelEq : label (canon l) = label r := l.property.choose_spec
  obtain ⟨op,ev⟩ := same_label (canon l) r labelEq
  refine ⟨max k (rowLabels n S l + 1),fun m hm => ?_⟩
  obtain ⟨le,gt⟩ := max_le_iff.mp hm
  have inCut : (canon l,endAtPath x) ∈ tasks w F S n m := by
    apply Finset.mem_product.mpr
    exact ⟨Finset.mem_image.mpr ⟨l,Finset.mem_preimage.mpr (Finset.mem_range.mpr gt),rfl⟩,
      Finset.mem_filter.mpr ⟨hk m le,hx⟩⟩
  have eq : (residual w (canon l) ((canon l).expected α) (c m)).val (endAtPath x) = 0 :=
    ((hb m).2.2.2.2.1 _ inCut).1
  have kill : (residual w r (r.expected α) (c m)).val g = 0 := by
    rw [residual,op,ev] at eq
    rw [residual_apply,same]
    have g0 : (stage w (c m)).val g = (stage w (c m)).val (endAtPath x) := same _ []
    rw [g0]
    exact eq
  refine ⟨kill,?_⟩
  have ur : IsUnramified r.p (stage w (c m)).val := blend_unramified w hw _ _ r.hp
  rw [equation,as_sum _ _ ur]
  exact sub_eq_zero.mp kill

#print axioms before_projection
end Preselect
end Individual
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut
