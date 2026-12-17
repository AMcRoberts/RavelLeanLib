/- Ravel Project, various models
Two-sided compact symbolic dynamics. Each finite allowed word occurs in
every sequence in the shift, and every group point admits an itinerary. -/
import Foundations.Substitutions.AdelicSadic.PhaseLaw
namespace PisotSpec.AdelicSadic.SadicGeomContext
open MeasureTheory TopologicalSpace Filter Topology Subst
noncomputable section
attribute [local instance] discrete_residue
variable {d : ℕ} [NeZero d] {F : Family d} (ctx : SadicGeomContext d F)
local notation "Seq" => ℤ → Fin d
local notation "G" => ctx.GroupSpace
def segmentAt (ω : Seq) (a : ℤ) (n : ℕ) := List.ofFn fun k : Fin n => ω (a+k)

omit [NeZero d] in
theorem segment_cont (a : ℤ) (n : ℕ) :
    Continuous (fun ω : Seq => fun k : Fin n => ω (a+k)) :=
  continuous_pi fun _ => continuous_apply _

theorem shift_closed (σ : ℕ → F.ι) : IsClosed (SadicSubshift F σ) := by
  unfold SadicSubshift
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun a => isClosed_iInter fun n =>
    (isClosed_discrete {p : Fin n → Fin d | InLang F σ (List.ofFn p)}).preimage (segment_cont a n)

omit [NeZero d] in
theorem shift_at (σ : ℕ → F.ι) (ω : Seq) (hw : ω ∈ SadicSubshift F σ) (i : ℤ) :
    (fun t => ω (t+i)) ∈ SadicSubshift F σ := by
  intro a n
  have h := hw (a+i) n
  simpa only [add_right_comm a i] using h

include ctx in
theorem shift_nonempty (σ : ℕ → F.ι) : (SadicSubshift F σ).Nonempty := by
  classical
  let j := Classical.arbitrary (Fin d)
  let W := fun m => segWord F σ 0 m j
  let R := ∑ i, ctx.v i
  have cap (i) : ctx.v i ≤ R := Finset.single_le_sum (f := ctx.v)
    (fun a _ => (ctx.hv_pos a).le) (Finset.mem_univ i)
  have enough (k : ℕ) : ∃ m, 2*k+1 ≤ (W m).length := by
    obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (((2*k+1 : ℕ):ℝ)*R / ctx.v j) ctx.hβ
    rw [div_lt_iff₀ (ctx.hv_pos j),← ctx.height_word σ m j] at hm
    have b (l : List (Fin d)) : (l.map ctx.v).sum ≤ (l.length:ℝ) * R := by
      induction l with
      | nil => simp
      | cons i l ih =>
        rw [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
        linarith [cap i]
    have t := lt_of_mul_lt_mul_right (hm.trans_le (b (W m))) ((ctx.hv_pos j).le.trans (cap j))
    exact ⟨m,by exact_mod_cast t.le⟩
  choose m hm using enough
  let v : ℕ → (Seq) := fun k t => (W (m k)).getD (t+k).toNat j
  obtain ⟨ω,_,φ,hφ,lim⟩ := isCompact_univ.tendsto_subseq
    (x := v) (fun _ => Set.mem_univ _)
  refine ⟨ω,?_⟩
  intro a n
  have agree : ∀ᶠ k in atTop, (fun r : Fin n => v (φ k) (a+r)) = fun r : Fin n => ω (a+r) :=
    ((segment_cont a n).tendsto ω |>.comp lim).eventually (isOpen_discrete {(fun r : Fin n => ω (a+r))} |>.mem_nhds (Set.mem_singleton _))
  obtain ⟨k,hk,e⟩ := ((eventually_ge_atTop (a.natAbs+n)).and agree).exists
  let l := φ k
  have hl : k ≤ l := hφ.id_le k
  refine ⟨m l,j,List.infix_iff_getElem?.mpr ⟨(a+l).toNat,?_,?_⟩⟩
  · simp only [List.length_ofFn]
    change n + _ ≤ (W (m l)).length
    have := hm l
    omega
  intro i hi
  have hn : i < n := by simpa using hi
  have t := congrFun e ⟨i,hn⟩
  have len : i+(a+l).toNat < (W (m l)).length := by have := hm l; omega
  rw [List.getElem?_eq_getElem len,List.getElem_ofFn]
  change (W (m l)).getD (a+(i:ℤ)+l).toNat j = ω (a+i) at t
  rw [show (a+(i:ℤ)+l).toNat = i+(a+l).toNat by omega,List.getD_eq_getElem _ _ len] at t
  exact congrArg some t

def reads (σ : ℕ → F.ι) (j : Fin d) (g : G) (ω : Seq) :=
  ∀ t : ℤ, ctx.orbit j t g ∈ ctx.domain σ (ω t)

theorem reads_closed (σ : ℕ → F.ι) (j : Fin d) :
    IsClosed {p : (G) × (Seq) | ctx.reads σ j p.1 p.2} := by
  unfold reads
  simp only [Set.ofPred_forall]
  apply isClosed_iInter
  intro t
  have eq : {p : (G) × (Seq) | ctx.orbit j t p.1 ∈ ctx.domain σ (p.2 t)} =
      ⋃ i, {p | ctx.orbit j t p.1 ∈ ctx.domain σ i} ∩ {p | p.2 t = i} := by
    ext p
    simp
  rw [eq]
  exact isClosed_iUnion_of_finite fun i =>
    ((ctx.domain_compact σ i).isClosed.preimage
      (show Continuous (fun p : (G) × (Seq) => ctx.orbit j t p.1) by unfold orbit; fun_prop)).inter
      (isClosed_eq ((continuous_apply t).comp continuous_snd) continuous_const)

theorem orbit_add (j : Fin d) (s t : ℤ) (g : G) :
    ctx.orbit j t (ctx.orbit j s g) = ctx.orbit j (t+s) g := by
  unfold orbit
  rw [add_comm t s,add_smul s t (ctx.project (ctx.tick j)),add_assoc]

theorem itinerary (σ : ℕ → F.ι) (j : Fin d) (g : G) :
    ∃ ω ∈ SadicSubshift F σ, ctx.reads σ j g ω := by
  let B := {p : (G) × (Seq) | ctx.reads σ j p.1 p.2} ∩
    (Prod.snd ⁻¹' SadicSubshift F σ)
  have cl : IsClosed B := (ctx.reads_closed σ j).inter ((shift_closed σ).preimage continuous_snd)
  have cp := (cl.isCompact.image continuous_fst).isClosed
  obtain ⟨ω,hω⟩ := ctx.shift_nonempty σ
  obtain ⟨x,h⟩ := ctx.orbit_coding σ ω hω j
  have sub : Set.range (fun m : ℤ => x + m • ctx.project (ctx.tick j)) ⊆ Prod.fst '' B := by
    rintro _ ⟨m,rfl⟩
    refine ⟨(ctx.orbit j m x,fun t => ω (t+m)),⟨?_,shift_at σ ω hω m⟩,rfl⟩
    intro t
    change ctx.orbit j t (ctx.orbit j m x) ∈ _
    rw [orbit_add]
    exact h _
  obtain ⟨⟨a,w⟩,⟨r,s⟩,e⟩ := closure_minimal sub cp (ctx.orbit_dense j x g)
  exact ⟨w,s,e ▸ r⟩

theorem unique_itinerary (hd : 2 ≤ d) (hv : ctx.v = F.ell) (σ : ℕ → F.ι) (j : Fin d) :
    ∀ᵐ g ∂ctx.haar, ∃! ω, ω ∈ SadicSubshift F σ ∧ ctx.reads σ j g ω := by
  filter_upwards [ctx.orbit_clear hd hv σ j] with g hg
  obtain ⟨w,hw,t⟩ := ctx.itinerary σ j g
  exact ⟨w,⟨hw,t⟩,fun v h => funext fun i => hg i (v i) (w i) (h.2 i) (t i)⟩
end
end PisotSpec.AdelicSadic.SadicGeomContext
