import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicSiteKernel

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

/-- The signed reading is a linear test of the sampling coefficients. -/
def signedTest (rs : List Rows) (y z : G) : Sites n →ₗ[ℂ] ℂ where
  toFun := signed w rs y z
  map_add' := by
    intro c d
    rw [signed,signed,signed,stage_add,map_add,Submodule.coe_add,
      Pi.add_apply,Pi.add_apply,add_sub_add_comm]
  map_smul' := by
    intro a c
    rw [signed,signed,stage_smul,map_smul,Submodule.coe_smul_of_tower,
      Pi.smul_apply,Pi.smul_apply,smul_sub]
    rfl

theorem preserved (rs : List Rows) (y z : G) (v : ℂ)
    (c : ℕ → Sites n) (one : ∀ m, (stage w (c m)).val 1 = 1)
    (pinAll : ∀ m, signed w rs y z (c m) = v) (ρ : Reader) :
    let f := ρ.field (fun m => stage w (c m))
    rawWord rs f y - rawWord rs f z = v ∧
      ∀ (U : Finset A) (k : ℕ), ∃ d : Sites n,
        (∃ a : {m : ℕ // k ≤ m} →₀ ℂ, d = a.sum fun i b => b • c i.val) ∧
        IsCuspForm (stage w d).val ∧ (stage w d).val 1 = 1 ∧
        (∀ g ∈ frameOrbit U, (stage w d).val g = f g) ∧
        signed w rs y z d = v := by
  intro f
  constructor
  · unfold f
    rw [read_word,read_word,← map_sub]
    exact (congrArg ρ.L (funext pinAll)).trans (ρ.constant _)
  intro U k
  obtain ⟨d,⟨a,rfl⟩,norm,eq⟩ := resample w c ρ U k
  let b := a.sum fun i t => t • c i.val
  have h : (stage w b).val 1 = 1 :=
    norm.trans ((congrArg ρ.L (funext one)).trans (ρ.constant _))
  obtain ⟨co,bd,left,cusp⟩ := (stage w b).property
  refine ⟨b,⟨a,rfl⟩,⟨fun e => one_ne_zero (h.symm.trans (congrFun e 1)),co,bd,left,cusp⟩,h,eq,?_⟩
  have mass : (∑ i ∈ a.support, a i) = 1 := by
    have q := (combine w (fun i : {m : ℕ // k ≤ m} => c i.val) a 1).symm.trans h
    simpa only [Finsupp.sum,one,mul_one] using q
  change signedTest w rs y z b = v
  have e (m : ℕ) : signedTest w rs y z (c m) = v := pinAll m
  simp only [b,Finsupp.sum,map_sum,map_smul,e,smul_eq_mul,← Finset.sum_mul,mass,one_mul]

/-- A single choice of prime, prefix and distinct children precedes the
choice of the reading and every finite cut. -/
def Pinned (S : Finset LocalHecke.Prime) (α : LocalHecke.Prime → Fin n → ℂ)
    (rs : List (HeckeConstraint n S)) : Prop :=
  ∃ (r : HeckeConstraint n S) (x : List (Address n S)) (s t : r.Sheet),
    s ≠ t ∧ (r.p :: primes x).Nodup ∧
    let y := endAtPath x * point r s
    let z := endAtPath x * point r t
    ∀ v : ℂ, ∃ c : ℕ → Sites n,
      (∀ m, signed w rs y z (c m) = v) ∧
      ∀ ρ : Reader,
        let f := ρ.field (fun m => stage w (c m))
        f 1 = 1 ∧ IsCuspidal f ∧ (∀ γ g, f (ratAdele n γ * g) = f g) ∧
        (∀ p ∉ S, IsUnramified p f) ∧
        (∀ g, Continuous (fun b : FiniteGL n => f (atFinite g b))) ∧
        (∀ ts : List (HeckeConstraint n S), rawWord ts f 1 = profile α ts) ∧
        (∀ q : HeckeConstraint n S, q.j = n → ∀ g, equation f α q g) ∧
        rawWord rs f y - rawWord rs f z = v ∧
        ∀ (U : Finset A) (k : ℕ), ∃ d : Sites n,
          (∃ a : {m : ℕ // k ≤ m} →₀ ℂ, d = a.sum fun i b => b • c i.val) ∧
          IsCuspForm (stage w d).val ∧ (stage w d).val 1 = 1 ∧
          (∀ g ∈ frameOrbit U, (stage w d).val g = f g) ∧
          signed w rs y z d = v

theorem fixed_history (hw : w ∈ S) (hn : 1 < n) :
    ∃ α : LocalHecke.Prime → Fin n → ℂ, Pinned w S α [] ∧
      ∀ rs : List Rows, (word rs (source w n)).val 1 ≠ profile α rs → Pinned w S α rs := by
  obtain ⟨α,c,top,live,read⟩ := survival (n:=n) w hw
  have make (rs : List Rows) (b : Sites n) (nz : (word rs (stage w b)).val 1 ≠ 0) :
      Pinned w S α rs := by
    obtain ⟨r,x,s,t,ne,nd,set⟩ := pin w hw hn rs b nz
    refine ⟨r,x,s,t,ne,nd,?_⟩
    intro y z v
    choose e root signedVal using fun m => set v (c m)
    have norm (m : ℕ) : (stage w (e m)).val 1 = 1 := (root m []).trans (live m).2
    refine ⟨e,signedVal,?_⟩
    intro ρ f
    have ur (p) (hp : p ∉ S) (m : ℕ) :
        IsUnramified p (stage w (e m)).val := blend_unramified w hw _ p hp
    refine ⟨(congrArg ρ.L (funext norm)).trans (ρ.constant _),cusp w e ρ,ρ.left _,
      fun p hp => ρ.unramified _ p (ur p hp),finite_cont w e ρ,?_,?_,
      preserved w rs y z v e norm signedVal ρ⟩
    · intro ts
      obtain ⟨k,hk⟩ := read ts
      unfold f
      rw [read_word]
      exact (ρ.agrees (y:=fun _ => profile α ts) k
        (fun m hm => (root m ts).trans (hk m hm))).trans (ρ.constant _)
    intro q hq g
    refine ρ.apply_equation _ α q g (ur _ q.hp) 0 (fun m _ => ?_)
    have u := ur _ q.hp m
    rw [equation,as_sum _ _ u,central_action q hq _ u,top q hq,one_mul]
    exact blend_global w _ _ _
  refine ⟨α,make [] (c 0) ((live 0).2.trans_ne one_ne_zero),?_⟩
  intro rs diff
  by_cases nz : profile α rs = 0
  · apply make rs (Finsupp.single 1 1)
    rw [total w hw]
    rw [nz] at diff
    change (Finsupp.single (1:G) (1:ℂ)).sum (fun g a => a * (node w rs).val.val g) ≠ 0
    rw [Finsupp.sum_single_index (zero_mul _),one_mul]
    exact diff
  obtain ⟨k,hk⟩ := read rs
  exact make rs (c k) ((hk k le_rfl).trans_ne nz)

#print axioms fixed_history

/-- In the return test the very word whose root disagrees with the
source admits one fixed child pair on every refinement. -/
theorem fixed_return (hn : 1 < n) (p : LocalHecke.Prime) :
    ∀ᶠ u : LocalHecke.Prime in cofinite, ∀ T : Finset LocalHecke.Prime, p ∉ T → u ∈ T →
      ∃ (α : LocalHecke.Prime → Fin n → ℂ) (rs : List (HeckeConstraint n T)),
        (word rs (source u n)).val 1 ≠ profile α rs ∧ Pinned u T α rs := by
  filter_upwards [return_separates hn p] with u sep
  intro T hp hu
  obtain ⟨α,_,pinAll⟩ := fixed_history u hu hn
  obtain ⟨rs,ne⟩ := not_forall.mp (sep T hp α)
  exact ⟨α,rs,ne,pinAll rs ne⟩

#print axioms fixed_return
end Individual
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut
