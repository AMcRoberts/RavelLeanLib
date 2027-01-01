import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicConcurrent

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

def orbitAt (w : P) (S : Finset P) (y : G) : Set G :=
  {z | ∃ (γ : GL (Fin n) ℚ) (a : List (CentralStep n S)) (u : goodMoves n S)
    (k : G) (t : ℝˣ), arch n k = 1 ∧ levelFour w (finite n k) ∧ 0 < t.val ∧
    z = ratAdele n γ * (y * (travel a)⁻¹) * u.val * k * dilation n t}

omit [NeZero n] in
theorem orbit_self (S : Finset P) (y : G) : y ∈ orbitAt w S y := by
  refine ⟨1,[],1,1,1,map_one _,?_,zero_lt_one,?_⟩
  · rw [map_one]
    exact Filter.Eventually.self_of_nhds (level_near w)
  change y = ratAdele n 1 * (y * (1:G)⁻¹) * (1:G) * 1 * dilation n 1
  have d : dilation n 1 = 1 := by
    apply joint
    · rw [dilation,arch_archEmbed,map_one,map_one]
    rw [dilation,finite_archEmbed,map_one]
  rw [d,map_one,inv_one,one_mul,mul_one,mul_one,mul_one,mul_one]

theorem word_orbit (hw : w ∈ S) (c : Sites n) (rs : List Rows) (y z : G)
    (hz : z ∈ orbitAt w S y) :
    (word rs (stage w c)).val z = (word rs (stage w c)).val y := by
  obtain ⟨γ,a,u,k,t,ha,hk,ht,rfl⟩ := hz
  let φ : spherical n S := ⟨stage w c,blend_unramified w hw c⟩
  have cent : φ ∈ centralSpace n S := blend_global w c
  rw [scale_word rs _ (scale_stage w c) t ht]
  have fixed := smooth_word w rs φ (smooth_stage w c) k ha hk
  exact (fixed _).trans ((same_value _ (homogeneous_word _ φ.property rs)
    (y * (travel a)⁻¹) γ u).trans (fixed_read φ cent a rs y))

theorem propagate (hw : w ∈ S) (c : Sites n) (α : P → Fin n → ℂ)
    (r q : Rows) (same : label r = label q) (y z : G) (hz : z ∈ orbitAt w S y)
    (law : equation (stage w c).val α r y) : equation (stage w c).val α q z := by
  have good : ∀ p ∉ S, IsUnramified p (stage w c).val := blend_unramified w hw c
  obtain ⟨op,val⟩ := same_label r q same
  rw [equation,as_sum _ _ (good _ r.hp),op,val] at law
  rw [equation,as_sum _ _ (good _ q.hp)]
  exact (word_orbit w hw c [q] y z hz).trans
    (law.trans (congrArg (q.expected α * ·) (word_orbit w hw c [] y z hz).symm))

omit [NeZero n] in
theorem schedule_labels (base : Rows) :
    ∃ (q : ℕ → Rows) (slot : Rows → ℕ → ℕ),
      (∀ r, Function.Injective (slot r)) ∧ ∀ r k, label (q (slot r k)) = label r := by
  let I := Set.range (label (n:=n) (S:=S))
  let loc (r : Rows) : I := ⟨label r,r,rfl⟩
  let e := rowLabels n S
  let code : (↥I × ℕ) → ℕ := fun z => Nat.pair (e z.1) z.2
  have inj : Function.Injective code := by
    rintro ⟨i,a⟩ ⟨j,b⟩ h
    have eq := congrArg Nat.unpair h
    simp only [code,Nat.unpair_pair,Prod.mk.injEq] at eq
    exact Prod.ext (e.injective eq.1) eq.2
  let _ : Nonempty (↥I × ℕ) := ⟨(loc base,0)⟩
  let slot := fun r k => code (loc r,k)
  refine ⟨fun k => canon (Function.invFun code k).1,slot,
    fun _ _ _ h => congrArg Prod.snd (inj h),?_⟩
  intro r k
  unfold slot
  dsimp only
  rw [Function.leftInverse_invFun inj _]
  exact (loc r).property.choose_spec

/-- All labels occur infinitely often in the same history. Each equation
holds on all translates of its selected endpoints under the stated actions. -/
theorem all_labels (hw : w ∈ S) (hn : 1 < n) :
    ∃ (α : P → Fin n → ℂ) (j : Pair n S), ∀ v : ℂ,
      ∃ (e : ℕ → Sites n) (i : Rows → ℕ → Pair n S),
        (∀ r, Function.Injective (fun m => (i r m).row.p)) ∧
        ∀ ρ : Reader, let f := ρ.field fun m => stage w (e m)
          f 1 = 1 ∧ f j.y - f j.z = v ∧ IsCuspidal f ∧
          (∀ γ g, f (ratAdele n γ * g) = f g) ∧
          (∀ p ∉ S, IsUnramified p f) ∧
          (∀ g, Continuous (fun b : FiniteGL n => f (atFinite g b))) ∧
          (∀ ts : List Rows, rawWord ts f 1 = profile α ts) ∧
          (∀ r : Rows, r.j = n → ∀ g, equation f α r g) ∧
          ∀ r m, ∀ g ∈ orbitAt w S (i r m).y, equation f α r g := by
  obtain ⟨α,j,run⟩ := scheduled w hw hn
  obtain ⟨q,slot,inj,labels⟩ := schedule_labels j.row
  refine ⟨α,j,fun v => ?_⟩
  obtain ⟨i,e,separate,_,live,read⟩ := run q v
  refine ⟨e,fun r k => i (slot r k),fun r => separate.comp (inj r),?_⟩
  intro ρ f
  obtain ⟨one,paid,cus,left,good,fc,words,top,_⟩ := read ρ
  refine ⟨one,paid,cus,left,good,fc,words,top,?_⟩
  intro r k g hg
  exact ρ.apply_equation (fun m => stage w (e m)) α r g
    (fun m => blend_unramified w hw (e m) _ r.hp) (slot r k + 1)
    (fun m hm => propagate w hw (e m) α _ r (labels r k) _ g hg (live _ m hm))

#print axioms all_labels
end Individual
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut
