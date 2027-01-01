import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicJointCut

namespace Foundations.NumberTheory.AbelianSurfaces.CyclicCut
open LocalHecke Matrix PointCounts.GlobalGLn PointCounts.GLOrbitTransport
open PointCounts.GlobalGLn.Challenge ATG ATG.Phase Scalar.Places Scalar.Betti
open NumberField RamanujanBound.Statement Foundations.Logic.Survival
open scoped Classical NumberField.AdeleRing
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
variable {n : ℕ} (w : LocalHecke.Prime) {S : Finset LocalHecke.Prime}
local notation "Rows" => HeckeConstraint n S
local notation "G" => GL (Fin n) 𝔸[ℚ]
local notation "Steps" => List (CentralStep n S)
local notation "Addr" => Address n S
open Filter Topology
open private archEmbed arch_archEmbed finite_archEmbed finiteEmbed finite_finiteEmbed
  arch_finiteEmbed finiteEmbed_mul continuous_archEmbed continuous_finiteEmbed
  from Foundations.NumberTheory.AbelianSurfaces.PointCounts.GLOrbitTransport

local notation "K" => integralLevelGL n


open private secondCountableAdele from Foundations.NumberTheory.AbelianSurfaces.PointCounts.GLOrbitTransport
namespace Individual
local notation "P" => LocalHecke.Prime
local notation "Γ" => GL (Fin n) ℤ

theorem sites_label (r t : Rows) (same : label r = label t) (ts : List Rows) (z : G) :
    sites z (r::ts) = sites z (t::ts) := by
  obtain ⟨p,hp,π,hπ,i,li,hi,g⟩ := r
  obtain ⟨q,hq,τ,hτ,j,lj,hj,h⟩ := t
  change (p,i) = (q,j) at same
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
  rw [sites,sites]
  rfl

theorem covers_sites (rs : List Rows) :
    ∃ k, ∀ m ≥ k, ∀ z ∈ sites 1 rs, z ∈ ends (blocks n S m) := by
  let f := fun r : Rows => (⟨label r,r,rfl⟩ : Set.range (label (n:=n) (S:=S)))
  let l := rs.map f
  have entry : l.map canon ∈ blocks n S (numbering n S l + 1) := by
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨l,Finset.mem_preimage.mpr (Finset.mem_range.mpr (Nat.lt_succ_self _)),rfl⟩)
  have e (xs : List Rows) (y : G) : sites y ((xs.map f).map canon) = sites y xs := by
    induction xs generalizing y with
    | nil => rfl
    | cons r xs ih =>
      rw [List.map_cons,List.map_cons,sites_label (canon (f r)) r (f r).property.choose_spec,sites,sites]
      simp_rw [ih]
  refine ⟨numbering n S l + 1,fun m hm z hz => ?_⟩
  exact Finset.mem_biUnion.mpr ⟨l.map canon,grows hm entry,(e rs 1).symm ▸ hz⟩

theorem path_mem (x : List Addr) (ts : List Rows) (z : G)
    (hz : z ∈ sites (endAtPath x) ts) : z ∈ sites 1 (ancestor x ++ ts) := by
  induction x generalizing ts with
  | nil => exact hz
  | cons a x ih =>
    rw [ancestor,List.append_assoc,List.singleton_append]
    apply ih
    rw [sites]
    let _ := localSheetsGLFintype a.1.p n a.1.j a.1.hj
    exact Finset.mem_biUnion.mpr ⟨a.2,Finset.mem_univ _,hz⟩

theorem path_cut (x : List Addr) :
    ∃ k, ∀ m ≥ k, endAtPath x ∈ ends (blocks n S m) := by
  obtain ⟨k,h⟩ := covers_sites (ancestor x ++ [])
  exact ⟨k,fun m hm => h m hm _ (path_mem x [] _ (by rw [sites]; exact Finset.mem_singleton_self _))⟩

variable [NeZero n]

/-- One choice of coefficients per depth. The rotation identity at an
indexed path holds for all continuations and all rotations from the same
cut onward, with no condition on repetitions in the path. -/
def Joint (F : Finset P) (e : ℕ → Sites n) (S : Finset P) : Prop :=
  ∀ x : List (Address n S), ∃ k, ∀ m ≥ k, ∀ g : Γ, Fixes F g → deep w g →
    ∀ ts : List (HeckeConstraint n S),
      (word ts (stage w (rotateSites g (e m)))).val (endAtPath x) =
        (word ts (stage w (e m))).val (endAtPath x)

theorem joint_history (hw : w ∈ S) (hn : 1 < n) :
    ∃ (α : P → Fin n → ℂ) (j : Pair n S), ∀ v : ℂ, ∃ e : ℕ → Sites n,
      Joint w j.used e S ∧
      (∀ m, signed (S:=S) w [] j.y j.z (e m) = v) ∧
      (∀ m, (stage w (e m)).val 1 = 1) ∧
      (∀ ts : List Rows, ∃ k, ∀ m ≥ k, (word ts (stage w (e m))).val 1 = profile α ts) ∧
      ∀ ρ : Reader, let f := ρ.field fun m => stage w (e m)
        f 1 = 1 ∧ f j.y - f j.z = v ∧ IsCuspidal f ∧
        (∀ γ g, f (ratAdele n γ * g) = f g) ∧
        (∀ p ∉ S, IsUnramified p f) ∧
        (∀ g, Continuous (fun b : FiniteGL n => f (atFinite g b))) ∧
        (∀ ts : List Rows, rawWord ts f 1 = profile α ts) ∧
        (∀ r : Rows, r.j = n → ∀ g, equation f α r g) := by
  obtain ⟨α,c,top,live,read⟩ := survival (n:=n) w hw
  obtain ⟨r,x,s,t,ne,nd,set⟩ := pin w hw hn ([] : List Rows) (c 0) ((live 0).2.trans_ne one_ne_zero)
  let j : Pair n S := ⟨r,x,s,t,ne,nd⟩
  refine ⟨α,j,fun v => ?_⟩
  choose b root hit using fun m => set v (c m)
  choose e keep law using fun m => joint_cut w j.used (blocks n S m) hw (b m)
  have same (m : ℕ) (ts : List Rows) :
      (word ts (stage w (e m))).val 1 = (word ts (stage w (c m))).val 1 :=
    (Protect.root w (keep m) ts).trans (root m ts)
  have norm (m : ℕ) : (stage w (e m)).val 1 = 1 := (same m []).trans (live m).2
  have contrast (m : ℕ) : signed (S:=S) w [] j.y j.z (e m) = v :=
    (Protect.pair w (keep m) j (Finset.Subset.refl _) []).trans (hit m)
  have ur (p) (hp : p ∉ S) (m : ℕ) :
      IsUnramified p (stage w (e m)).val := blend_unramified w hw _ p hp
  have stable (ts : List Rows) : ∃ k, ∀ m ≥ k, (word ts (stage w (e m))).val 1 = profile α ts := by
    obtain ⟨k,hk⟩ := read ts
    exact ⟨k,fun m hm => (same m ts).trans (hk m hm)⟩
  refine ⟨e,?_,contrast,norm,stable,?_⟩
  · intro a
    obtain ⟨k,hk⟩ := path_cut a
    refine ⟨k,fun m hm g fix dg ts => ?_⟩
    rw [rotate_word w hw g dg]
    exact law m _ (hk m hm) ⟨g,fix,dg⟩ ts
  intro ρ f
  refine ⟨(congrArg ρ.L (funext norm)).trans (ρ.constant _),
    (preserved (S:=S) w [] j.y j.z v e norm contrast ρ).1,cusp w e ρ,ρ.left _,
    fun p hp => ρ.unramified _ p (ur p hp),finite_cont w e ρ,?_,?_⟩
  · intro ts
    obtain ⟨k,hk⟩ := stable ts
    unfold f
    rw [read_word]
    exact (ρ.agrees (y:=fun _ => profile α ts) k hk).trans (ρ.constant _)
  intro r hr g
  refine ρ.apply_equation _ α r g (ur _ r.hp) 0 (fun m _ => ?_)
  have u := ur _ r.hp m
  rw [equation,as_sum _ _ u,central_action r hr _ u,top r hr,one_mul]
  exact blend_global w _ _ _

#print axioms joint_history
end Individual
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut
