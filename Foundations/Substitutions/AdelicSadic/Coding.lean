/- Ravel Project, various models
Coding and bounded discrepancy for every directive and every word.
Construct a complete two-sided path by nested compactness, without
assuming recognizability. The frequency calculation is from the project
proof of Dan Rust and Claude, Theorem B. -/
import Foundations.Substitutions.AdelicSadic.Fundamental
namespace PisotSpec.AdelicSadic.SadicGeomContext
open Matrix MeasureTheory Filter Topology Subst
noncomputable section
attribute [local instance] discrete_residue
variable {d : ℕ} [NeZero d] {F : Family d} (ctx : SadicGeomContext d F)
local notation "E" => Ambient F.mat
local notation "Z" => Fin d → ℤ

def frequency (i : Fin d) := ctx.u i / ∑ r, ctx.u r

theorem discrepancy : ∃ B : ℝ, ∀ σ : ℕ → F.ι, ∀ w : List (Fin d), InLang F σ w →
    ∀ i, |(w.count i : ℝ) - w.length * ctx.frequency i| ≤ B := by
  obtain ⟨Cc, hCc0, hCc⟩ := ctx.hnorm_coercive
  set B_fac := 2 * (ctx.c₁ / (1 - ctx.nu) + ctx.letterBound)
  have hsu := ctx.u_sum_ne_zero
  let freq : Fin d → ℝ := fun i => ctx.u i / ∑ j : Fin d, ctx.u j
  have hfreq_bound : ∀ σ : ℕ → F.ι, ∀ (x : List (Fin d)), InLang F σ x →
      ∀ i : Fin d, |(x.count i : ℝ) - (x.length : ℝ) * freq i| ≤
        (1 + d * ‖ctx.u‖ / |∑ j : Fin d, ctx.u j|) * (Cc * B_fac) := by
    intro σ x hx i
    set Δ : Fin d → ℝ := fun r => (x.count r : ℝ)
    have hpΔ : ‖proj ctx.u ctx.v Δ‖ ≤ Cc * B_fac :=
      (hCc _).trans (mul_le_mul_of_nonneg_left (ctx.factor_bound σ hx) hCc0)
    set t := psiR ctx.v Δ / psiR ctx.v ctx.u
    have hdec : ∀ r, Δ r = proj ctx.u ctx.v Δ r + t * ctx.u r := fun r => by
      simp only [proj, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, t]; ring
    have hsumΔ : ∑ r : Fin d, Δ r = (x.length : ℝ) := sum_count_eq_length x
    have ht_eq : t * ∑ r : Fin d, ctx.u r = (x.length : ℝ) - ∑ r : Fin d, proj ctx.u ctx.v Δ r := by
      have : ∑ r : Fin d, Δ r = ∑ r : Fin d, proj ctx.u ctx.v Δ r + t * ∑ r : Fin d, ctx.u r := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun r _ => hdec r
      linarith
    have htfreq : t * ctx.u i - (x.length : ℝ) * freq i =
        -(∑ r : Fin d, proj ctx.u ctx.v Δ r) * freq i := by
      have ht' : t = ((x.length : ℝ) - ∑ r : Fin d, proj ctx.u ctx.v Δ r) / ∑ r : Fin d, ctx.u r :=
        eq_div_of_mul_eq hsu ht_eq
      rw [ht']
      simp only [freq]; ring
    have hdiff : Δ i - (x.length : ℝ) * freq i =
        proj ctx.u ctx.v Δ i - (∑ r : Fin d, proj ctx.u ctx.v Δ r) * freq i := by
      rw [hdec i, add_sub_assoc, htfreq]; ring
    have hsumP : |∑ r : Fin d, proj ctx.u ctx.v Δ r| ≤ d * ‖proj ctx.u ctx.v Δ‖ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ r : Fin d, |proj ctx.u ctx.v Δ r| ≤ ∑ _r : Fin d, ‖proj ctx.u ctx.v Δ‖ :=
            Finset.sum_le_sum fun r _ => norm_le_pi_norm (proj ctx.u ctx.v Δ) r
        _ = d * ‖proj ctx.u ctx.v Δ‖ := by simp
    have hfreq_norm : |freq i| ≤ ‖ctx.u‖ / |∑ j : Fin d, ctx.u j| := by
      simp only [freq, abs_div]
      exact div_le_div_of_nonneg_right (norm_le_pi_norm ctx.u i) (abs_nonneg _)
    rw [show (x.count i : ℝ) - (x.length : ℝ) * freq i = Δ i - (x.length : ℝ) * freq i from rfl, hdiff]
    calc |proj ctx.u ctx.v Δ i - (∑ r : Fin d, proj ctx.u ctx.v Δ r) * freq i|
        ≤ |proj ctx.u ctx.v Δ i| + |∑ r : Fin d, proj ctx.u ctx.v Δ r| * |freq i| := by
          simpa [abs_mul] using abs_sub_le (proj ctx.u ctx.v Δ i) 0
            ((∑ r : Fin d, proj ctx.u ctx.v Δ r) * freq i)
      _ ≤ ‖proj ctx.u ctx.v Δ‖ + (d * ‖proj ctx.u ctx.v Δ‖) * (‖ctx.u‖ / |∑ j : Fin d, ctx.u j|) :=
          add_le_add (norm_le_pi_norm (proj ctx.u ctx.v Δ) i)
            (mul_le_mul hsumP hfreq_norm (abs_nonneg _) (by positivity))
      _ = (1 + d * ‖ctx.u‖ / |∑ j : Fin d, ctx.u j|) * ‖proj ctx.u ctx.v Δ‖ := by ring
      _ ≤ (1 + d * ‖ctx.u‖ / |∑ j : Fin d, ctx.u j|) * (Cc * B_fac) :=
          mul_le_mul_of_nonneg_left hpΔ (by positivity)
  exact ⟨_,hfreq_bound⟩

def Codes (σ : ℕ → F.ι) (ω : ℤ → Fin d) (p : ℤ → E) : Prop :=
  ∀ t, p t ∈ ctx.subtile σ (ω t) ∧ p (t+1) = p t + ctx.tick (ω t)

theorem finite_path (σ : ℕ → F.ι) (ω : ℤ → Fin d) (hω : ω ∈ SadicSubshift F σ)
    (k : ℕ) : ∃ p : ℤ → E, ∀ t : ℤ, -(k:ℤ) ≤ t → t ≤ k →
      p t ∈ ctx.tailSet σ (ω t) k ∧ p (t+1) = p t + ctx.tick (ω t) := by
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
  · dsimp only; rw [step,← List.append_assoc,ctx.end_tick]

theorem coded (σ : ℕ → F.ι) (ω : ℤ → Fin d) (hω : ω ∈ SadicSubshift F σ) :
    ∃ p : ℤ → E, ctx.Codes σ ω p := by
  classical
  let K (t : ℤ) := closure (ctx.tailSet σ (ω t) 0)
  let P := Set.univ.pi K
  have compact : IsCompact P := isCompact_univ_pi (fun t => ctx.compact_tail σ (ω t) 0)
  let B (k : ℕ) : Set (ℤ → E) := {p ∈ P | ∀ t : ℤ, -(k:ℤ) ≤ t → t ≤ k →
    p t ∈ closure (ctx.tailSet σ (ω t) k) ∧
    (t < k → p (t+1) = p t + ctx.tick (ω t))}
  have cl (k) : IsClosed (B k) := by
    apply compact.isClosed.inter
    change IsClosed {p : ℤ → E | ∀ t : ℤ, -(k:ℤ) ≤ t → t ≤ k → p t ∈ closure (ctx.tailSet σ (ω t) k) ∧ (t < k → p (t+1) = p t + ctx.tick (ω t))}
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun t => isClosed_iInter fun _ => isClosed_iInter fun _ => ?_
    apply (isClosed_closure.preimage (continuous_apply _)).inter
    change IsClosed {p : ℤ → E | t < k → p (t+1) = p t + ctx.tick (ω t)}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_eq (continuous_apply _) ((continuous_apply _).add continuous_const)
  have some (k) : (B k).Nonempty := by
    obtain ⟨p,hp⟩ := ctx.finite_path σ ω hω k
    choose z hz using fun t => ctx.subtile_nonempty σ (ω t)
    let q (t : ℤ) := if -(k:ℤ) ≤ t ∧ t ≤ k then p t else z t
    refine ⟨q,?_,?_⟩
    · intro t _
      unfold q
      split
      · rename_i h
        exact subset_closure (ctx.tail_anti σ _ (Nat.zero_le k) (hp t h.1 h.2).1)
      · exact Set.mem_iInter.mp (hz t) 0
    · intro t lo hi
      rw [show q t = p t from if_pos ⟨lo,hi⟩]
      exact ⟨subset_closure (hp t lo hi).1,fun l => by
        rw [show q (t+1) = p (t+1) from if_pos (by omega)]
        exact (hp t lo hi).2⟩
  have dec (k) : B (k+1) ⊆ B k := by
    intro p h
    refine ⟨h.1,fun t lo hi => ?_⟩
    have a := h.2 t (by omega) (by omega)
    exact ⟨closure_mono (ctx.tail_anti _ _ (Nat.le_succ k)) a.1,fun l => a.2 (by omega)⟩
  obtain ⟨p,hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    B dec some (compact.of_isClosed_subset (cl 0) (fun _ h => h.1)) cl
  refine ⟨p,fun t => ?_⟩
  have H (m : ℕ) := (Set.mem_iInter.mp hp (t.natAbs+1+m)).2 t (by omega) (by omega)
  exact ⟨Set.mem_iInter.mpr fun m => closure_mono
    (ctx.tail_anti _ _ (Nat.le_add_left m (t.natAbs+1))) (H m).1,(H 0).2 (by omega)⟩
end
end PisotSpec.AdelicSadic.SadicGeomContext
