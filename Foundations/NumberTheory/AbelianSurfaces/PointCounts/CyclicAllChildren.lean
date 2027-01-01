import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicPairAverage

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

theorem outside_count (r t : Rows) (hr : r.j = 1) (ht : t.j = n-1)
    (same : r.p = t.p) (s : r.Sheet) : outsideCount r t s = t.degree - 1 := by
  let _ := localSheetsGLFintype t.p n t.j t.hj
  obtain ⟨j,hj,uniq⟩ := single_return r t hr ht same s
  let _ : Unique {a : t.Sheet // returnsTo r t s a} :=
    ⟨⟨⟨j,hj⟩⟩,fun a => Subtype.ext (uniq a.val a.property)⟩
  have h := Fintype.card_subtype_compl (returnsTo r t s)
  have one : Fintype.card {a : t.Sheet // returnsTo r t s a} = 1 := Fintype.card_unique
  rw [one] at h
  exact h

theorem all_children (hw : w ∈ S) (hn : 1 < n) :
    ∃ (α : P → Fin n → ℂ) (j : Pair n S), ∀ (v : ℂ)
      (r t : Rows), r.j = 1 → t.j = n-1 → r.p = t.p → r.p ∉ j.used →
      ∃ e : ℕ → Sites n, ∀ ρ : Reader,
        let f := ρ.field fun m => stage w (e m)
        f 1 = 1 ∧ f j.y - f j.z = v ∧ IsCuspidal f ∧
        (∀ γ g, f (ratAdele n γ * g) = f g) ∧
        (∀ p ∉ S, IsUnramified p f) ∧
        (∀ g, Continuous (fun b : FiniteGL n => f (atFinite g b))) ∧
        (∀ q : Rows, q.j = n → ∀ g, equation f α q g) ∧
        (∀ ts : List Rows, rawWord ts f 1 = profile α ts) ∧
        ∀ (s : r.Sheet) (a : t.Sheet), ∀ g ∈ orbitAt w S (point r s * point t a),
          f g = (if returnsTo r t s a then 1 else (r.expected α * t.expected α / r.degree - 1) / ((t.degree - 1 : ℕ) : ℂ)) ∧
          (∀ ts : List Rows, rawWord ts f g = profile α ts * f g) ∧
          ∀ q : Rows, equation f α q g := by
  obtain ⟨α,c,top,live,read⟩ := survival (n:=n) w hw
  obtain ⟨q,x,l,h,ne,nd,set⟩ := pin w hw hn ([] : List Rows) (c 0) ((live 0).2.trans_ne one_ne_zero)
  let j : Pair n S := ⟨q,x,l,h,ne,nd⟩
  refine ⟨α,j,?_⟩
  intro v r t hr ht same away
  choose b root hit using fun m => set v (c m)
  choose e keep aligned using fun m => all_steps w hw hn j.used r t hr ht same away (b m)
  have atRoot (m : ℕ) (ts : List Rows) :
      (word ts (stage w (e m))).val 1 = (word ts (stage w (c m))).val 1 :=
    (Protect.root w (keep m) ts).trans (root m ts)
  have norm (m : ℕ) : (stage w (e m)).val 1 = 1 := (atRoot m []).trans (live m).2
  have contrast (m : ℕ) : signed (S:=S) w [] j.y j.z (e m) = v :=
    (Protect.pair w (keep m) j (Finset.Subset.refl _) []).trans (hit m)
  have ur (p) (hp : p ∉ S) (m : ℕ) :
      IsUnramified p (stage w (e m)).val := blend_unramified w hw _ p hp
  refine ⟨e,?_⟩
  intro ρ f
  refine ⟨(congrArg ρ.L (funext norm)).trans (ρ.constant _),
    (preserved (S:=S) w [] j.y j.z v e norm contrast ρ).1,cusp w e ρ,ρ.left _,
    fun p hp => ρ.unramified _ p (ur p hp),finite_cont w e ρ,?_,?_,?_⟩
  · intro u hu g
    refine ρ.apply_equation _ α u g (ur _ u.hp) 0 (fun m _ => ?_)
    have good := ur _ u.hp m
    rw [equation,as_sum _ _ good,central_action u hu _ good,top u hu,one_mul]
    exact blend_global w _ _ _
  · intro ts
    obtain ⟨k,hk⟩ := read ts
    unfold f
    rw [read_word]
    exact (ρ.agrees (y:=fun _ => profile α ts) k
      (fun m hm => (atRoot m ts).trans (hk m hm))).trans (ρ.constant _)
  intro s a g hg
  by_cases ha : returnsTo r t s a
  · have atReturn (ts : List Rows) : rawWord ts f g = profile α ts := by
      have moved : rawWord ts f g = rawWord ts f (1 * point r s * point t a) := by
        rw [one_mul]
        unfold f
        rw [read_word,read_word]
        exact congrArg ρ.L (funext fun m => word_orbit w hw _ ts _ _ hg)
      refine moved.trans ((return_read w hw e ρ r t s a ha ts 1).trans ?_)
      obtain ⟨k,hk⟩ := read ts
      rw [read_word]
      exact (ρ.agrees (y:=fun _ => profile α ts) k
        (fun m hm => (atRoot m ts).trans (hk m hm))).trans (ρ.constant _)
    have value : f g = 1 := atReturn []
    rw [if_pos ha]
    refine ⟨value,fun ts => ?_,fun q => ?_⟩
    · rw [value,mul_one,atReturn]
    apply (equation_of_read w hw e ρ q g α).mpr
    exact (atReturn [q]).trans (congrArg (q.expected α * ·) value.symm)
  rw [if_neg ha]
  let value := (r.expected α * t.expected α / r.degree - 1) / ((t.degree - 1 : ℕ) : ℂ)
  have all (ts : List Rows) : rawWord ts f g = profile α ts * value := by
    obtain ⟨k,hk⟩ := read (r::t::ts)
    obtain ⟨l,hl⟩ := read ts
    unfold f
    rw [read_word]
    refine (ρ.agrees (y:=fun _ => profile α ts * value) (max k l) ?_).trans (ρ.constant _)
    intro m hm
    obtain ⟨mk,ml⟩ := max_le_iff.mp hm
    have atChild := (aligned m [] List.nodup_nil (by simp [primes]) ts s).2 a ha
    rw [endAtPath,one_mul,root m,root m,hk m mk,hl m ml,outside_count r t hr ht same s] at atChild
    rw [word_orbit w hw _ ts _ _ hg,atChild]
    change ((r.expected α * (t.expected α * profile α ts)) / _ - profile α ts) / _ = _
    unfold value
    rw [← mul_div_assoc,mul_sub,mul_one,← mul_div_assoc,← mul_assoc,mul_comm _ (profile α ts)]
  have actual : f g = value := (all []).trans (one_mul value)
  refine ⟨actual,fun ts => (all ts).trans (congrArg (profile α ts * ·) actual.symm),fun u => ?_⟩
  apply (equation_of_read w hw e ρ u g α).mpr
  exact (all [u]).trans (congrArg₂ (· * ·) (mul_one (u.expected α)) actual.symm)

#print axioms outside_count
#print axioms all_children
end Individual
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut
