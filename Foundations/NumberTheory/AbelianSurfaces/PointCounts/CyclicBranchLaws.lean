import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicBranchSteps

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

/-- The child sequence and the field are fixed before the choice of
the Hecke row. The original signed pair keeps its prescribed difference. -/
theorem branch_laws (hw : w ∈ S) (hn : 1 < n) :
    ∃ (α : P → Fin n → ℂ) (j : Pair n S), ∀ v : ℂ,
      ∃ (i : ℕ → Pair n S) (e : ℕ → Sites n),
      Function.Injective (fun m => (i m).row.p) ∧
      (∀ m, signed (S:=S) w [] j.y j.z (e m) = v) ∧
      (∀ take k, ∀ q : Rows, ∃ l, ∀ m ≥ l, ∀ g ∈ orbitAt w S (endAtPath (branch i take k)),
        equation (stage w (e m)).val α q g) ∧
      ∀ ρ : Reader, let f := ρ.field fun m => stage w (e m)
        f 1 = 1 ∧ f j.y - f j.z = v ∧ IsCuspidal f ∧
        (∀ γ g, f (ratAdele n γ * g) = f g) ∧
        (∀ p ∉ S, IsUnramified p f) ∧
        (∀ g, Continuous (fun b : FiniteGL n => f (atFinite g b))) ∧
        (∀ ts : List Rows, rawWord ts f 1 = profile α ts) ∧
        (∀ r : Rows, r.j = n → ∀ g, equation f α r g) ∧
        (∀ take k, ∀ g ∈ orbitAt w S (endAtPath (branch i take k)), ∀ q : Rows, equation f α q g) ∧
        ∀ take k, ∀ g ∈ orbitAt w S (endAtPath (branch i take k)), ∀ ts : List Rows,
          rawWord ts f g = profile α ts * f g := by
  obtain ⟨α,c,top,live,read⟩ := survival (n:=n) w hw
  obtain ⟨r,x,s,t,ne,nd,set⟩ := pin w hw hn ([] : List Rows) (c 0) ((live 0).2.trans_ne one_ne_zero)
  let j : Pair n S := ⟨r,x,s,t,ne,nd⟩
  refine ⟨α,j,fun v => ?_⟩
  choose b root hit using fun m => set v (c m)
  obtain ⟨i,e,inj,keep,law⟩ := branch_steps w hw hn j.used b
  have same (m : ℕ) (ts : List Rows) :
      (word ts (stage w (e m))).val 1 = (word ts (stage w (c m))).val 1 :=
    (Protect.root w (keep m) ts).trans (root m ts)
  have norm (m : ℕ) : (stage w (e m)).val 1 = 1 := (same m []).trans (live m).2
  have contrast (m : ℕ) : signed (S:=S) w [] j.y j.z (e m) = v :=
    (Protect.pair w (keep m) j (Finset.Subset.refl _) []).trans (hit m)
  have ur (p) (hp : p ∉ S) (m : ℕ) :
      IsUnramified p (stage w (e m)).val := blend_unramified w hw _ p hp
  have atPoint (take : ℕ → Bool) (k : ℕ) (ts : List Rows) :
      ∃ l, ∀ m ≥ l, ∀ g ∈ orbitAt w S (endAtPath (branch i take k)),
        (word ts (stage w (e m))).val g =
        profile α (ancestor (branch i take k)) * profile α ts / volume (branch i take k) := by
    obtain ⟨l,hl⟩ := read (ancestor (branch i take k) ++ ts)
    refine ⟨max k l,?_⟩
    intro m hm g hg
    obtain ⟨lt,le⟩ := max_le_iff.mp hm
    rw [word_orbit w hw _ ts _ _ hg,law take k m lt ts,root m,hl m le]
    simp only [profile,List.map_append,List.prod_append]
  have eq (take : ℕ → Bool) (k : ℕ) (q : Rows) : ∃ l, ∀ m ≥ l, ∀ g ∈ orbitAt w S (endAtPath (branch i take k)),
      equation (stage w (e m)).val α q g := by
    obtain ⟨a,ha⟩ := atPoint take k [q]
    obtain ⟨b,hb⟩ := atPoint take k []
    refine ⟨max a b,?_⟩
    intro m hm g hg
    obtain ⟨ma,mb⟩ := max_le_iff.mp hm
    rw [equation,as_sum _ _ (ur _ q.hp m)]
    change (word [q] (stage w (e m))).val g = q.expected α * (word (S:=S) [] (stage w (e m))).val g
    rw [ha m ma g hg,hb m mb g hg]
    change _ * (q.expected α * 1) / _ = q.expected α * (_ * 1 / _)
    rw [mul_one,mul_one,← mul_div_assoc,mul_comm (q.expected α)]
  refine ⟨i,e,inj,contrast,eq,?_⟩
  intro ρ f
  refine ⟨(congrArg ρ.L (funext norm)).trans (ρ.constant _),
    (preserved (S:=S) w [] j.y j.z v e norm contrast ρ).1,cusp w e ρ,ρ.left _,
    fun p hp => ρ.unramified _ p (ur p hp),finite_cont w e ρ,?_,?_,?_,?_⟩
  · intro ts
    obtain ⟨k,hk⟩ := read ts
    unfold f
    rw [read_word]
    exact (ρ.agrees (y:=fun _ => profile α ts) k
      (fun m hm => (same m ts).trans (hk m hm))).trans (ρ.constant _)
  · intro r hr g
    refine ρ.apply_equation _ α r g (ur _ r.hp) 0 (fun m _ => ?_)
    have u := ur _ r.hp m
    rw [equation,as_sum _ _ u,central_action r hr _ u,top r hr,one_mul]
    exact blend_global w _ _ _
  · intro take k g hg q
    obtain ⟨l,h⟩ := eq take k q
    exact ρ.apply_equation _ α q g (ur _ q.hp) l (fun m hm => h m hm g hg)
  intro take k g hg ts
  have exactRead (xs : List Rows) :
      rawWord xs f g = profile α (ancestor (branch i take k)) * profile α xs / volume (branch i take k) := by
    obtain ⟨l,h⟩ := atPoint take k xs
    unfold f
    rw [read_word]
    exact (ρ.agrees (y:=fun _ => profile α (ancestor (branch i take k)) * profile α xs / volume (branch i take k))
      l (fun m hm => h m hm g hg)).trans (ρ.constant _)
  rw [exactRead ts,show f g = _ from exactRead []]
  change _ = profile α ts * (profile α (ancestor (branch i take k)) * 1 / _)
  rw [mul_one,← mul_div_assoc,mul_comm (profile α ts)]

#print axioms branch_laws
end Individual
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut
