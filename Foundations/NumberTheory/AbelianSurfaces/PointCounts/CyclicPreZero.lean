import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicPreWitness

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

/-- Prepare a common dual witness. The rotated coefficients are used
only to certify consistency on a finite row space. -/
theorem witness (hw : w ∈ S) (hn : 1 < n) :
    ∃ (α : P → Fin n → ℂ) (b e : ℕ → Sites n),
      (∀ m, Protect w S F (b m) (e m)) ∧
      (∀ m, (stage w (e m)).val 1 = 1) ∧
      ∀ ρ : Reader, let f := ρ.field fun m => stage w (e m)
        f 1 = 1 ∧ (∀ ts : List Rows, rawWord ts f 1 = profile α ts) ∧
        ∀ y, Target w F S y → ∀ q : Rows, rowValue α f q y = 0 := by
  obtain ⟨α,b,top,live,read⟩ := survival (n:=n) w hw
  choose e keep step using fun m => joint_cut w F (blocks n S m) hw (b m)
  have support : Joint w F e S := by
    intro x
    obtain ⟨k,hk⟩ := path_cut x
    refine ⟨k,fun m hm g fix dg ts => ?_⟩
    rw [rotate_word w hw g dg]
    exact step m _ (hk m hm) ⟨g,fix,dg⟩ ts
  have norm (m : ℕ) : (stage w (e m)).val 1 = 1 :=
    (Protect.root w (keep m) []).trans (live m).2
  refine ⟨α,b,e,keep,norm,?_⟩
  intro ρ f
  have root (ts : List Rows) : rawWord ts f 1 = profile α ts := by
    obtain ⟨k,hk⟩ := read ts
    unfold f
    rw [read_word]
    exact (ρ.agrees (y:=fun _ => profile α ts) k
      (fun m hm => (Protect.root w (keep m) ts).trans (hk m hm))).trans (ρ.constant _)
  refine ⟨root [],root,?_⟩
  intro y h q
  rw [rowValue,traceAt,exact_filter,sub_eq_zero]
  exact (target_words w F e ρ α hw hn support root y h [q]).trans
    (congrArg (· * f y) (mul_one _))

/-- The marked coordinate, all protected path readings and all requested
root tests are retained when the residual projection is performed. -/
theorem batch (hw : w ∈ S) (hn : 1 < n) :
    ∃ (α : P → Fin n → ℂ) (b : ℕ → Sites n),
      ∀ (T : Finset (Rows × G)), (∀ t ∈ T, Target w F S t.2) →
      ∀ (W : Finset (List Rows)) (k : ℕ),
      ∃ (a : {m : ℕ // k ≤ m} →₀ ℂ),
        let input := a.sum fun i z => z • b i.val
        let d := correct w F α T input
        Protect w S F input d ∧ IsCuspForm (stage w d).val ∧ (stage w d).val 1 = 1 ∧
        (∀ ts ∈ W, (word ts (stage w d)).val 1 = profile α ts) ∧
        (∀ t ∈ T, (residual w t.1 (t.1.expected α) d).val t.2 = 0 ∧
          equation (stage w d).val α t.1 t.2) ∧
        ∀ R : Finset P, ¬ CommonOutside S R (stage w d).val := by
  obtain ⟨α,b,e,keep,_,run⟩ := witness w F hw hn
  obtain ⟨ρ⟩ := reader_exists
  obtain ⟨one,root,van⟩ := run ρ
  refine ⟨α,b,?_⟩
  intro T eligible W k
  let U := insert (frameIndex (1:G)) (T.image fun t => frameIndex t.2)
  let Q := T.image Prod.fst
  obtain ⟨d,⟨a,rfl⟩,norm,read⟩ := frame_table w hw e ρ α U W Q k
  let input := a.sum fun i z => z • b i.val
  let alt := a.sum fun i z => z • e i.val
  let d := correct w F α T input
  have old : Protect w S F input alt :=
    retain_sum w F a (fun i => b i.val) (fun i => e i.val) (fun i => keep i.val)
  have before (t : Rows × G) (ht : t ∈ T) :
      (residual w t.1 (t.1.expected α) alt).val t.2 = 0 := by
    have mem : t.2 ∈ frameOrbit U := index_mem (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨t,ht,rfl⟩))
    exact ((read _ mem).2.2 t.1 (Finset.mem_image.mpr ⟨t,ht,rfl⟩)).trans (van _ (eligible t ht) _)
  have ok : Protect w S F input d := safe w F α T input alt old before
  have saved (ts : List Rows) :
      (word ts (stage w d)).val 1 = (word ts (stage w alt)).val 1 :=
    (Protect.root w ok ts).trans (Protect.root w old ts).symm
  have mark : (stage w d).val 1 = 1 := (saved []).trans (norm.trans one)
  obtain ⟨co,bd,left,z⟩ := (stage w d).property
  refine ⟨a,ok,⟨fun h => one_ne_zero (mark.symm.trans (congrFun h 1)),co,bd,left,z⟩,mark,?_,?_,?_⟩
  · intro ts ht
    have mem : (1:G) ∈ frameOrbit U := index_mem (Finset.mem_insert_self _ _)
    exact (saved ts).trans (((read _ mem).2.1 ts ht).2.trans ((exact_filter _ _ _).trans (root ts)))
  · intro t ht
    have kill := zero w F α T input t ht
    refine ⟨kill,?_⟩
    have u : IsUnramified t.1.p (stage w d).val := blend_unramified w hw d _ t.1.hp
    change equation (stage w d).val α t.1 t.2
    rw [equation,as_sum _ _ u]
    exact sub_eq_zero.mp kill
  intro R
  have idRead : ρ.field (fun _ => stage w d) = (stage w d).val := funext fun g => ρ.constant _
  have reject := outside_continuity_test w hn hw R (fun _ => d) ρ
  dsimp only at reject
  rw [idRead] at reject
  exact fun flat => reject (mark.trans_ne one_ne_zero) flat co

#print axioms batch
end Preselect
end Individual
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut
