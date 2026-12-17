/- Ravel Project, various models
Take a joint limit of words and marked positions. The word and its
residue class always come from the very same occurrence. -/
import Foundations.Substitutions.AdelicSadic.Records
namespace PisotSpec.AdelicSadic.SadicGeomContext
open Matrix Subst Filter Topology
noncomputable section
attribute [local instance] discrete_residue
variable {d : ℕ} [NeZero d] {F : Family d} (ctx : SadicGeomContext d F)
local notation "E" => Ambient F.mat
local notation "Seq" => ℤ → Fin d

def fits (σ : ℕ → F.ι) (ω : Seq) (p : ℤ → E) (t : ℤ) (n L : ℕ) :=
  (segmentAt ω t L,read F.mat n (p t).2) ∈ Set.range (recordAt F σ n L)

def marked (σ : ℕ → F.ι) (ω : Seq) (p : ℤ → E) :=
  ctx.Codes σ ω p ∧ ∀ t n L, short F σ n L → fits σ ω p t n L
theorem finite_marked (σ : ℕ → F.ι) (ω : ℤ → Fin d) (hω : ω ∈ SadicSubshift F σ)
    (k : ℕ) : ∃ p : ℤ → E, ∀ t : ℤ, -(k:ℤ) ≤ t → t ≤ k →
      p t ∈ ctx.tailSet σ (ω t) k ∧ p (t+1) = p t + ctx.tick (ω t) ∧
      ∀ n L : ℕ, n ≤ k → t+L ≤ k → short F σ n L → fits σ ω p t n L := by
  let W := List.ofFn (fun i : Fin (2*k+1) => ω (-(k:ℤ)+i))
  obtain ⟨N,hN⟩ := ctx.lang_occurs_ge σ (x := W) (hω _ _)
  let j := Classical.arbitrary (Fin d)
  obtain ⟨l,r,e⟩ := hN (N+k) (by omega) j
  let pos (t : ℤ) := (t+k).toNat
  refine ⟨fun t => ctx.liftAddress (ab (l ++ W.take (pos t))),?_⟩
  intro t ht hu
  have hi : pos t < W.length := by simp [W,pos]; omega
  have z : W[pos t] = ω t := by
    simp only [W,List.getElem_ofFn]
    congr 1
    unfold pos; omega
  have step : W.take (pos (t+1)) = W.take (pos t) ++ [ω t] := by
    rw [show pos (t+1) = pos t + 1 by unfold pos; omega,List.take_succ_eq_append_getElem hi,z]
  constructor
  · have h : (l ++ W.take (pos t)) ++ [ω t] <+: segWord F σ 0 (N+k) j := by
      rw [List.append_assoc,← step,← e]
      exact ⟨W.drop (pos (t+1)) ++ r,by simp [← List.append_assoc];rw [List.append_assoc l,List.take_append_drop]⟩
    exact Set.mem_iUnion₂.mpr ⟨N+k,Nat.le_add_left _ _,_,⟨j,_,h,rfl⟩,rfl⟩
  constructor
  · dsimp only; rw [step,← List.append_assoc,ctx.end_tick]
  intro n L hn htL h
  have reach : pos t + L ≤ W.length := by simp only [W,List.length_ofFn]; unfold pos; omega
  have a : l.length + pos t < (segWord F σ 0 (N+k) j).length := by
    rw [← e,List.length_append,List.length_append]; omega
  have b : l.length + pos t + L ≤ (segWord F σ 0 (N+k) j).length := by
    rw [← e,List.length_append,List.length_append]; omega
  have recd := segment_record σ h (by omega : n ≤ N+k) j _ a b
  rw [← e,List.append_assoc,List.drop_append,List.drop_eq_nil_of_le (by omega : l.length ≤ l.length+pos t),
    List.nil_append,Nat.add_sub_cancel_left,List.take_add,List.take_append_of_le_length le_rfl,
    List.take_length,List.drop_left,List.take_append_of_le_length hi.le,
    List.drop_append_of_le_length hi.le,List.take_append_of_le_length
      (show L ≤ (W.drop (pos t)).length by rw [List.length_drop]; omega)] at recd
  have eword : (W.drop (pos t)).take L = segmentAt ω t L := by
    apply List.ext_getElem
    · simp [List.length_take,List.length_drop,segmentAt]
      omega
    · intro i ha hb
      rw [List.getElem_take,List.getElem_drop]
      simp only [W,segmentAt,List.getElem_ofFn]
      congr 1
      unfold pos; omega
  rw [eword] at recd
  exact recd

theorem marked_exists (σ : ℕ → F.ι) (ω : Seq) (hω : ω ∈ SadicSubshift F σ) :
    ∃ p : ℤ → E, ctx.marked σ ω p := by
  classical
  have := internal_sc F.mat F.nonsingular
  choose p hp using ctx.finite_marked σ ω hω
  choose z hz using fun t => ctx.subtile_nonempty σ (ω t)
  let y (k : ℕ) (t : ℤ) := if -(k:ℤ) ≤ t ∧ t ≤ k then p k t else z t
  have ev (t : ℤ) : ∀ᶠ k in atTop, y k t = p k t ∧ -(k:ℤ) ≤ t ∧ t ≤ k := by
    filter_upwards [eventually_ge_atTop t.natAbs] with k hk
    exact ⟨if_pos (by omega),by omega⟩
  have cp := isCompact_univ_pi (fun t => ctx.compact_tail σ (ω t) 0)
  have good (k : ℕ) : y k ∈ Set.univ.pi (fun t => closure (ctx.tailSet σ (ω t) 0)) := by
    intro t _
    unfold y
    split
    · rename_i h
      exact subset_closure (ctx.tail_anti σ _ (Nat.zero_le k) (hp k t h.1 h.2).1)
    · exact Set.mem_iInter.mp (hz t) 0
  obtain ⟨q,_,φ,hφ,lim⟩ := cp.tendsto_subseq good
  have l (t : ℤ) : Tendsto (fun k => p (φ k) t) atTop (𝓝 (q t)) := by
    apply (tendsto_pi_nhds.mp lim t).congr'
    exact (hφ.tendsto_atTop.eventually (ev t)).mono (fun _ h => h.1)
  refine ⟨q,?_,?_⟩
  · intro t
    have e := hφ.tendsto_atTop.eventually (ev t)
    refine ⟨Set.mem_iInter.mpr (fun n => ?_),?_⟩
    · apply isClosed_closure.mem_of_tendsto (l t)
      filter_upwards [e,hφ.tendsto_atTop.eventually (eventually_ge_atTop n)] with k u v
      exact subset_closure (ctx.tail_anti σ _ v (hp _ t u.2.1 u.2.2).1)
    · exact tendsto_nhds_unique_of_eventuallyEq (l (t+1)) ((l t).add_const _)
        (e.mono fun k u => (hp _ t u.2.1 u.2.2).2.1)
  · intro t n L h
    have r := ((continuous_read F.mat n).tendsto (q t).2).comp ((continuous_snd.tendsto (q t)).comp (l t))
    have eq := r.eventually ((isOpen_discrete {read F.mat n (q t).2}).mem_nhds (Set.mem_singleton _))
    obtain ⟨k,e,u,v⟩ := (eq.and (hφ.tendsto_atTop.eventually ((ev t).and
      (eventually_ge_atTop (n+L+t.natAbs))))).exists
    have t0 := (hp (φ k) t u.2.1 u.2.2).2.2 n L (by omega) (by omega) h
    change read F.mat n (p (φ k) t).2 = _ at e
    unfold fits at *
    rwa [e] at t0
end
end PisotSpec.AdelicSadic.SadicGeomContext
