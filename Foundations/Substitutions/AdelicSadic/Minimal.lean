/- Ravel Project, various models
Compact marked extensions of the two-sided language. Minimality turns a
difference of two synchronized paths into a translation on the whole extension. -/
import Foundations.Substitutions.AdelicSadic.Marked
namespace PisotSpec.AdelicSadic.SadicGeomContext
open Matrix Subst Filter Topology
noncomputable section
attribute [local instance] discrete_residue
variable {d : ℕ} [NeZero d] {F : Family d} (ctx : SadicGeomContext d F)
local notation "E" => Ambient F.mat
local notation "Seq" => ℤ → Fin d
abbrev Tracks (F : Family d) := (ℤ → Fin d) × (ℤ → Ambient F.mat)
local notation "T" => Tracks F

def move (s : ℤ) (x : T) : T := (fun i => x.1 (i+s),fun i => x.2 (i+s))
def translate (v : E) (x : T) : T := (x.1,fun i => x.2 i + v)
def allowed (σ : ℕ → F.ι) : Set (T) := {x | x.1 ∈ SadicSubshift F σ ∧ ctx.marked σ x.1 x.2}

omit [NeZero d] in
theorem translated (v : E) : Continuous (translate v) := by unfold translate; fun_prop

theorem allowed_move (σ : ℕ → F.ι) {x : T} (hx : x ∈ ctx.allowed σ) (s : ℤ) :
    move s x ∈ ctx.allowed σ := by
  refine ⟨shift_at _ _ hx.1 s,fun i => ⟨(hx.2.1 (i+s)).1,?_⟩,?_⟩
  · simp only [move,add_right_comm i 1 s]
    exact (hx.2.1 _).2
  · intro i n L h
    simpa only [fits,segmentAt,move,add_right_comm i s] using hx.2.2 (i+s) n L h

theorem allowed_closed (σ : ℕ → F.ι) : IsClosed (ctx.allowed σ) := by
  change IsClosed ((Prod.fst ⁻¹' SadicSubshift F σ) ∩
    ({x : T | ctx.Codes σ x.1 x.2} ∩ {x : T | ∀ t n L, short F σ n L → fits σ x.1 x.2 t n L}))
  refine ((shift_closed σ).preimage continuous_fst).inter (IsClosed.inter ?_ ?_)
  · unfold Codes
    simp only [Set.ofPred_forall]
    apply isClosed_iInter
    intro t
    have e : {x : T | x.2 t ∈ ctx.subtile σ (x.1 t)} =
        ⋃ i, {x : T | x.1 t = i} ∩ {x | x.2 t ∈ ctx.subtile σ i} := by ext; simp
    have h : IsClosed {x : T | x.2 t ∈ ctx.subtile σ (x.1 t)} := by
      rw [e]
      exact isClosed_iUnion_of_finite fun i => (isClosed_eq
        ((continuous_apply t).comp continuous_fst) continuous_const).inter
        ((ctx.compact_subtile σ i).isClosed.preimage ((continuous_apply t).comp continuous_snd))
    exact h.inter (isClosed_eq ((continuous_apply (t+1)).comp continuous_snd)
      (((continuous_apply t).comp continuous_snd).add
        ((continuous_of_discreteTopology (f := ctx.tick)).comp ((continuous_apply t).comp continuous_fst))))
  · simp only [Set.ofPred_forall]
    refine isClosed_iInter fun t => isClosed_iInter fun n => isClosed_iInter fun L =>
      isClosed_iInter fun _ => ?_
    let f (x : T) := ((fun i : Fin L => x.1 (t+i)),read F.mat n (x.2 t).2)
    have hc : Continuous f := ((segment_cont t L).comp continuous_fst).prodMk
      ((continuous_read _ _).comp (continuous_snd.comp ((continuous_apply t).comp continuous_snd)))
    exact (isClosed_discrete {u : (Fin L → Fin d) × Residue F.mat n |
      (List.ofFn u.1,u.2) ∈ Set.range (recordAt F σ n L)}).preimage hc

theorem allowed_compact (σ : ℕ → F.ι) : IsCompact (ctx.allowed σ) := by
  have a : IsCompact (ctx.region σ) := isCompact_iUnion (fun i => ctx.compact_subtile σ i)
  apply ((shift_closed σ).isCompact.prod (isCompact_univ_pi (fun _ : ℤ => a))).of_isClosed_subset
    (ctx.allowed_closed σ)
  exact fun x hx => ⟨hx.1,fun t _ => Set.mem_iUnion.mpr ⟨_,(hx.2.1 t).1⟩⟩

def subsystem (σ : ℕ → F.ι) (S : Set (T)) : Prop :=
  S ⊆ ctx.allowed σ ∧ S.Nonempty ∧ IsClosed S ∧ ∀ s : ℤ, ∀ x ∈ S, move s x ∈ S

theorem minimal_exists (σ : ℕ → F.ι) : ∃ S, Minimal (ctx.subsystem σ) S := by
  have base : ctx.subsystem σ (ctx.allowed σ) := by
    obtain ⟨ω,hω⟩ := ctx.shift_nonempty σ
    obtain ⟨p,hp⟩ := ctx.marked_exists σ ω hω
    exact ⟨Set.Subset.rfl,⟨(ω,p),hω,hp⟩,ctx.allowed_closed σ,fun s _ hx => ctx.allowed_move σ hx s⟩
  apply zorn_superset {S | ctx.subsystem σ S}
  intro c hc chain
  rcases c.eq_empty_or_nonempty with h | ⟨l,hl⟩
  · exact ⟨_,base,by simp [h]⟩
  have prop (s : c) : ctx.subsystem σ s.val := hc s.property
  have : Nonempty c := ⟨⟨l,hl⟩⟩
  have dir : Directed (· ⊇ ·) (fun s : c => s.val) := by
    intro x y
    rcases chain.total x.property y.property with e|e
    · exact ⟨x,Set.Subset.rfl,e⟩
    · exact ⟨y,e,Set.Subset.rfl⟩
  have t := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    _ dir (fun s => (prop s).2.1)
    (fun s => (ctx.allowed_compact σ).of_isClosed_subset (prop s).2.2.1 (prop s).1)
    (fun s => (prop s).2.2.1)
  refine ⟨⋂ s : c, s.val,⟨(Set.iInter_subset _ (⟨l,hl⟩ : c)).trans (prop ⟨l,hl⟩).1,
    t,isClosed_iInter (fun s => (prop s).2.2.1),?_⟩,fun s hs => Set.iInter_subset _ (⟨s,hs⟩ : c)⟩
  exact fun a x hx => Set.mem_iInter.mpr fun s =>
    (prop s).2.2.2 a x (Set.mem_iInter.mp hx s)

theorem constant_difference (σ : ℕ → F.ι) (ω : Seq) (x y : ℤ → E)
    (hx : ctx.Codes σ ω x) (hy : ctx.Codes σ ω y) (t : ℤ) :
    y t - x t = y 0 - x 0 := by
  have step (i) : y (i+1)-x (i+1) = y i-x i := by rw [(hx i).2,(hy i).2]; abel
  induction t using Int.induction_on with
  | zero => rfl
  | succ i ih => rw [step,ih]
  | pred i ih => rw [← step,sub_add_cancel,ih]

theorem minimal_translate {σ : ℕ → F.ι} {S : Set (T)} (mini : Minimal (ctx.subsystem σ) S)
    (v : E) (h : ∃ x ∈ S, translate v x ∈ S) :
    ∀ x ∈ S, ∀ k : ℕ, translate (k • v) x ∈ S := by
  have a := mini.1
  have b : ctx.subsystem σ (S ∩ (translate v ⁻¹' S)) :=
    ⟨fun _ ht => a.1 ht.1,h,a.2.2.1.inter (a.2.2.1.preimage (translated v)),
      fun s x hx => ⟨a.2.2.2 s x hx.1,a.2.2.2 s (translate v x) hx.2⟩⟩
  have t := mini.2 b Set.inter_subset_left
  intro x hx k
  induction k with
  | zero => simpa [translate] using hx
  | succ k ih =>
    have e := (t ih).2
    change translate v (translate (k • v) x) ∈ S at e
    simpa only [translate,Prod.fst,Prod.snd,add_assoc,add_smul,one_smul,Nat.succ_eq_add_one] using e
end
end PisotSpec.AdelicSadic.SadicGeomContext
