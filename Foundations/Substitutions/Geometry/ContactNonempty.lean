import Foundations.Substitutions.Geometry.NeighborGraph

/-!
# An infinite walk in the neighbor graph is a nonempty contact

If a sequence of guarded edge pairs `(e_k, e'_k)` with `d_{k+1} = A⁻¹(d_k + dq e'_k − dq e_k)` and
bounded `γ d_k` exists, then `contact d_0 b_0 b'_0` is nonempty.  The two tile towers
`S_m + Φ^m (tile b_m)` are nested in `tile b_0`; along a subsequence `Φ^m` is small on bounded sets,
the telescoping identity `γ d_0 = Σ_{k<m} Φ^k γ(dq e_k − dq e'_k) + Φ^m γ d_m` holds, and compactness
of the two tiles supplies the limit points.

Consequence: every vertex of a neighbor-graph certificate that can reach a cycle is a genuine
nonempty contact; a certificate's vertex set must contain all of them.
-/

namespace Foundations.Substitutions.Geometry

open Filter Topology

namespace SelfReplicatingTiling

variable {T B E Q : Type*} [NormedAddCommGroup T] [Fintype B] [DecidableEq B] [Fintype E]
  [AddCommGroup Q] (S : SelfReplicatingTiling T B E Q)

theorem iter_add (m : ℕ) (a b : T) : (S.Φ^[m]) (a + b) = (S.Φ^[m]) a + (S.Φ^[m]) b := by
  induction m generalizing a b with
  | zero => simp
  | succ m ih => simp only [Function.iterate_succ_apply, map_add, ih]

theorem iter_sub (m : ℕ) (a b : T) : (S.Φ^[m]) (a - b) = (S.Φ^[m]) a - (S.Φ^[m]) b := by
  have h := S.iter_add m (a - b) b
  rw [sub_add_cancel] at h
  rw [h]; abel

/-- Along a suitable sequence of times, `Φ` is as small as we like on a fixed ball. -/
theorem phi_small (r : ℝ) (hr : 0 < r) :
    ∀ j : ℕ, ∃ m : ℕ, ∀ z : T, ‖z‖ ≤ r → ‖(S.Φ^[m]) z‖ ≤ min r (1 / ((j : ℝ) + 1)) := by
  intro j
  induction j with
  | zero =>
    obtain ⟨k, hk⟩ := S.Φ_contract r (min r 1) (lt_min hr one_pos)
    exact ⟨k, fun z hz => by simpa using (hk z hz).le⟩
  | succ j ih =>
    obtain ⟨m, hm⟩ := ih
    have hpos : 0 < min r (1 / ((j : ℝ) + 1)) := lt_min hr (by positivity)
    obtain ⟨k, hk⟩ := S.Φ_contract (min r (1 / ((j : ℝ) + 1))) (min r (1 / (((j + 1 : ℕ) : ℝ) + 1)))
      (lt_min hr (by positivity))
    refine ⟨k + m, fun z hz => ?_⟩
    rw [Function.iterate_add_apply]
    exact (hk _ (hm z hz)).le

theorem tile_bounded (b : B) : ∃ R : ℝ, ∀ y ∈ S.tile b, ‖y‖ ≤ R := by
  obtain ⟨R, hR⟩ := (S.tile_compact b).isBounded.exists_norm_le
  exact ⟨R, hR⟩

theorem walk_contact_nonempty (hne : ∀ b, (S.tile b).Nonempty)
    (d : ℕ → Q) (b b' : ℕ → B) (e e' : ℕ → E)
    (hl : ∀ k, S.letter (e k) = b k) (hl' : ∀ k, S.letter (e' k) = b' k)
    (hp : ∀ k, S.parent (e k) = b (k + 1)) (hp' : ∀ k, S.parent (e' k) = b' (k + 1))
    (hd : ∀ k, S.A (d (k + 1)) = d k + S.dq (e' k) - S.dq (e k))
    (hbdd : ∃ R : ℝ, ∀ k, ‖S.γ (d k)‖ ≤ R) :
    (S.contact (d 0) (b 0) (b' 0)).Nonempty := by
  classical
  -- partial sums of the two addresses
  let P : (ℕ → E) → ℕ → T := fun f m => ∑ k ∈ Finset.range m, (S.Φ^[k]) (S.γ (S.dq (f k)))
  -- (a) tower inclusion
  have tower : ∀ (f : ℕ → E) (c : ℕ → B), (∀ k, S.letter (f k) = c k) →
      (∀ k, S.parent (f k) = c (k + 1)) → ∀ m, ∀ y ∈ S.tile (c m), P f m + (S.Φ^[m]) y ∈ S.tile (c 0) := by
    intro f c hlf hpf m
    induction m with
    | zero => intro y hy; simpa [P] using hy
    | succ m ih =>
      intro y hy
      have hbr : S.γ (S.dq (f m)) + S.Φ y ∈ S.tile (c m) := by
        have := S.branch_sub (f m) ⟨y, by rw [hpf m]; exact hy, rfl⟩
        rwa [hlf m] at this
      have := ih _ hbr
      have e1 : P f m + (S.Φ^[m]) (S.γ (S.dq (f m)) + S.Φ y) = P f (m + 1) + (S.Φ^[m + 1]) y := by
        rw [S.iter_add, Function.iterate_succ_apply]
        simp only [P, Finset.sum_range_succ]
        abel
      rwa [e1] at this
  have towerb := tower e b hl hp
  have towerb' := tower e' b' hl' hp'
  -- (b) telescoping
  have tele : ∀ m, S.γ (d 0) = P e m - P e' m + (S.Φ^[m]) (S.γ (d m)) := by
    intro m
    induction m with
    | zero => simp [P]
    | succ m ih =>
      have h0 : S.Φ (S.γ (d (m + 1))) = S.γ (d m) + S.γ (S.dq (e' m)) - S.γ (S.dq (e m)) := by
        have := congrArg S.γ (hd m)
        rw [S.A_γ] at this
        rw [map_sub, map_add] at this
        exact this
      have h1 : S.γ (d m) = S.Φ (S.γ (d (m + 1))) + S.γ (S.dq (e m)) - S.γ (S.dq (e' m)) := by
        rw [h0]; abel
      rw [ih]
      conv_lhs => rw [h1]
      rw [S.iter_sub, S.iter_add]
      simp only [P, Finset.sum_range_succ, Function.iterate_succ_apply]
      abel
  -- bounds
  obtain ⟨Rd, hRd⟩ := hbdd
  obtain ⟨Rt, hRt⟩ : ∃ Rt : ℝ, ∀ c : B, ∀ y ∈ S.tile c, ‖y‖ ≤ Rt := by
    choose f hf using S.tile_bounded
    exact ⟨Finset.univ.sup' ⟨b 0, Finset.mem_univ _⟩ f, fun c y hy =>
      (hf c y hy).trans (Finset.le_sup' f (Finset.mem_univ c))⟩
  set r : ℝ := |Rd| + 2 * |Rt| + 1 with hr
  have hrpos : 0 < r := by positivity
  choose m hm using S.phi_small r hrpos
  choose y hy using fun j => hne (b (m j))
  choose y' hy' using fun j => hne (b' (m j))
  let z : ℕ → T := fun j => P e (m j) + (S.Φ^[m j]) (y j)
  let z' : ℕ → T := fun j => P e' (m j) + (S.Φ^[m j]) (y' j)
  have hz : ∀ j, z j ∈ S.tile (b 0) := fun j => towerb (m j) _ (hy j)
  have hz' : ∀ j, z' j ∈ S.tile (b' 0) := fun j => towerb' (m j) _ (hy' j)
  obtain ⟨⟨x, x'⟩, hxx, φ, hφ, hlim⟩ := ((S.tile_compact (b 0)).prod (S.tile_compact (b' 0))).tendsto_subseq
    (x := fun j => (z j, z' j)) (fun j => ⟨hz j, hz' j⟩)
  have hxz : Tendsto (fun j => z (φ j)) atTop (𝓝 x) := (continuous_fst.tendsto _).comp hlim
  have hxz' : Tendsto (fun j => z' (φ j)) atTop (𝓝 x') := (continuous_snd.tendsto _).comp hlim
  -- the difference tends to γ d_0
  have hdiff : Tendsto (fun j => z (φ j) - z' (φ j)) atTop (𝓝 (S.γ (d 0))) := by
    have heq : ∀ j, z j - z' j - S.γ (d 0) = (S.Φ^[m j]) (y j - y' j - S.γ (d (m j))) := by
      intro j
      have := tele (m j)
      simp only [z, z', S.iter_sub]
      rw [this]; abel
    have hsmall : ∀ j, ‖z j - z' j - S.γ (d 0)‖ ≤ 1 / ((j : ℝ) + 1) := by
      intro j
      rw [heq j]
      have hnorm : ‖y j - y' j - S.γ (d (m j))‖ ≤ r := by
        calc ‖y j - y' j - S.γ (d (m j))‖ ≤ ‖y j - y' j‖ + ‖S.γ (d (m j))‖ := norm_sub_le _ _
          _ ≤ (‖y j‖ + ‖y' j‖) + ‖S.γ (d (m j))‖ := by gcongr; exact norm_sub_le _ _
          _ ≤ r := by
            have h1 := hRt _ _ (hy j)
            have h2 := hRt _ _ (hy' j)
            have h3 := hRd (m j)
            simp only [hr]
            linarith [le_abs_self Rt, le_abs_self Rd]
      exact (hm j _ hnorm).trans (min_le_right _ _)
    have h0 : Tendsto (fun j => z j - z' j - S.γ (d 0)) atTop (𝓝 0) := by
      apply squeeze_zero_norm hsmall
      exact tendsto_one_div_add_atTop_nhds_zero_nat
    have h0φ := h0.comp hφ.tendsto_atTop
    have := h0φ.add_const (S.γ (d 0))
    simpa using this
  have hd : x - x' = S.γ (d 0) := tendsto_nhds_unique (hxz.sub hxz') hdiff
  refine ⟨x, hxx.1, ?_⟩
  rw [show x - S.γ (d 0) = x' by rw [← hd]; abel]
  exact hxx.2

end SelfReplicatingTiling

end Foundations.Substitutions.Geometry

#print axioms Foundations.Substitutions.Geometry.SelfReplicatingTiling.walk_contact_nonempty
