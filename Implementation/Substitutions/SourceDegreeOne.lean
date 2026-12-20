import Implementation.Substitutions.SourceTilingBlock
import Foundations.Substitutions.Geometry.GammaLastChildDescent
import Foundations.Substitutions.ComponentActions.HistoryMultiplicity

/-!
# Multiplicity one from Property (F) and first-letter coincidence

Per-row certificate: if every translated Γ-tile descends along the parent map to a zero-seed
state `(0, a)` (the MT Property (F)), and the first-letter map `a ↦ head (σ a)` merges all
letters into one (the zero-seed face of strong coincidence), then the exact covering degree is
`1`, so the Γ-translated subtiles form a tiling off their boundaries.
-/

namespace Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge

open Implementation.Substitutions Foundations.Substitutions
open Foundations.FiniteAdelicCarrier.Executable Foundations.Spectral
open Foundations.Substitutions.Dynamics Foundations.WordSubstitution
open Foundations.Substitutions.Geometry.ExactGamma Foundations.Substitutions.Geometry
open Foundations.RauzyTiling Foundations.Spectral.BetaPrimary
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The substitution of an admitted relation. -/
abbrev pσ (p : SourceData) := p.sigma

theorem pσ_ne_nil (p : SourceData) (b : Fin p.N) : pσ p b ≠ [] :=
  p.nonErasing.image_ne_nil b

/-- The first letter of the image of `b`. -/
def phead (p : SourceData) (b : Fin p.N) : Fin p.N :=
  (pσ p b).head (pσ_ne_nil p b)

/-- Zero-seed coincidence: any two letters have the same iterated first letter after some
number of steps (the first-letter face of strong coincidence; decidable on each row). -/
def HeadCoincides (p : SourceData) : Prop :=
  ∀ a a' : Fin p.N, ∃ n : ℕ, (phead p)^[n] a = (phead p)^[n] a'

theorem pv_digit (p : SourceData) (i : pE p) :
    pv p (pdq p i) = (((pL p).get i).pre.map p.perronData.omega_dual).sum := by
  show p.expanding.value (digitQ p ((pL p).get i)) = _
  exact value_rationalize_wordPowerBasisVector_sum (p.ring)
    p.perronData (finAlphabetTable p.N) p.weight p.expanding _

theorem pmap_zero (p : SourceData) (b : Fin p.N) :
    (sourceTiling p).pmap (0, b) = (0, phead p b) := by
  have hG : ((0 : PQ p), b) ∈ (sourceTiling p).Gam :=
    ⟨by simp [sourceTiling], by
      show pv p 0 < _
      rw [map_zero]; exact p.perronData.omega_dual_pos b⟩
  obtain ⟨hpar, h0, h1⟩ := (sourceTiling p).pe_spec _ hG
  set i := (sourceTiling p).pe _ hG with hi
  have hv : pv p (pdq p i) ≤ 0 := by
    have : (sourceTiling p).v ((sourceTiling p).A (0 : PQ p) - (sourceTiling p).dq i) =
        - pv p (pdq p i) := by
      show pv p (pA p 0 - pdq p i) = _
      rw [map_sub, map_zero, map_zero, zero_sub]
    rw [this] at h0; linarith
  have hpre : ((pL p).get i).pre = [] := by
    rw [pv_digit] at hv
    by_contra hne
    obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil hne
    rw [hx] at hv
    simp only [List.map_cons, List.sum_cons] at hv
    have hs : 0 ≤ (xs.map p.perronData.omega_dual).sum :=
      List.sum_nonneg (fun y hy => by
        obtain ⟨a, -, rfl⟩ := List.mem_map.1 hy
        exact (p.perronData.omega_dual_pos a).le)
    have := p.perronData.omega_dual_pos x
    linarith
  have hdec := (finAlphabetTable p.N).mem_steps_decomposition
    (p.sigma) (List.get_mem (pL p) i)
  have hpar' : ((pL p).get i).parent = b := hpar
  rw [hpar', hpre] at hdec
  have hlet : ((pL p).get i).letter = phead p b := by
    unfold phead
    have : (pσ p b) = ((pL p).get i).letter :: ((pL p).get i).suffix := by simpa using hdec
    simp [this]
  have hdq : pdq p i = 0 := by
    apply Subtype.ext
    show digitQ p ((pL p).get i) = 0
    unfold digitQ
    rw [hpre]
    funext j; simp [rationalizeZVector, zcoeff, zzero]
  have := (sourceTiling p).pmap_fst (0, b) hG
  apply Prod.ext
  · show ((sourceTiling p).pmap (0, b)).1 = 0
    rw [this]
    show (pA p 0 - pdq p i) = 0
    rw [map_zero, hdq, sub_zero]
  · show ((sourceTiling p).pmap (0, b)).2 = phead p b
    rw [(sourceTiling p).pmap_snd (0, b) hG]
    exact hlet

theorem pmap_zero_iter (p : SourceData) (n : ℕ) (b : Fin p.N) :
    (sourceTiling p).pmap^[n] (0, b) = (0, (phead p)^[n] b) := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, pmap_zero, ih]

/-! ### Property (F) as a chain statement -/

theorem sumω_take_succ (p : SourceData) (l : List (Fin p.N)) (t : ℕ) (ht : t < l.length) :
    ((l.take (t + 1)).map p.perronData.omega_dual).sum =
      ((l.take t).map p.perronData.omega_dual).sum +
        p.perronData.omega_dual (l.get ⟨t, ht⟩) := by
  have hdec : l.take (t + 1) = l.take t ++ [l.get ⟨t, ht⟩] := by
    rw [List.take_add_one]
    congr 1
    rw [List.getElem?_eq_getElem ht]
    rfl
  rw [hdec, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
    List.map_nil, List.sum_nil, add_zero]

theorem sumω_take_mono (p : SourceData) (l : List (Fin p.N)) {t t' : ℕ} (h : t ≤ t')
    (ht' : t' ≤ l.length) :
    ((l.take t).map p.perronData.omega_dual).sum ≤
      ((l.take t').map p.perronData.omega_dual).sum := by
  induction t', h using Nat.le_induction with
  | base => exact le_rfl
  | succ t' h ih =>
    refine (ih (by omega)).trans ?_
    rw [sumω_take_succ p l t' (by omega)]
    have := p.perronData.omega_dual_pos (l.get ⟨t', by omega⟩)
    linarith

theorem value_child (p : SourceData) (x : QCoordinateState p.rel.length) (l : List (Fin p.N))
    (t : ℕ) :
    p.expanding.value (rationalBetaMul (p.ring) x -
        rationalizeZVector (p.ring).rank
          (wordPowerBasisVector (p.ring).rank p.weight (l.take t))) =
      p.perronData.lam * p.expanding.value x -
        ((l.take t).map p.perronData.omega_dual).sum := by
  rw [map_sub, p.expanding.beta,
    value_rationalize_wordPowerBasisVector_sum (p.ring) p.perronData
      (finAlphabetTable p.N) p.weight p.expanding]

theorem decomp_get {α : Type*} (l pre suf : List α) (a : α) (h : l = pre ++ [a] ++ suf) :
    pre = l.take pre.length ∧ ∃ hk : pre.length < l.length, l.get ⟨pre.length, hk⟩ = a := by
  subst h
  refine ⟨by simp, by simp, by simp [List.getElem_append]⟩

theorem pmap_eq_of_child (p : SourceData) (q : PQ p) (b : Fin p.N)
    (hG : (q, b) ∈ (sourceTiling p).Gam) (p1 : QCoordinateState p.rel.length × Fin p.N)
    (hrel : GammaLastChild.childRel (pσ p) (p.ring) p.weight (q.val, b) p1)
    (hp1 : p1 ∈ exactGammaStates (p.ring) (pσ p)
      (finAlphabetTable p.N) p.weight p.perronData p.expanding) :
    p1 = (((sourceTiling p).pmap (q, b)).1.val, ((sourceTiling p).pmap (q, b)).2) := by
  obtain ⟨j, hj, hj2, hj1⟩ := hrel
  obtain ⟨hpar, h0, h1⟩ := (sourceTiling p).pe_spec _ hG
  set i := (sourceTiling p).pe _ hG with hi
  set e := (pL p).get i with he
  have hdec := (finAlphabetTable p.N).mem_steps_decomposition
    (p.sigma) (List.get_mem (pL p) i)
  have hparent : e.parent = b := hpar
  rw [hparent] at hdec
  have hdec' : pσ p b = e.pre ++ [e.letter] ++ e.suffix := hdec
  obtain ⟨hpre, hklt, hlet'⟩ := decomp_get (pσ p b) e.pre e.suffix e.letter hdec'
  set k := e.pre.length with hk
  have hlet : e.letter = (pσ p b).get ⟨k, hklt⟩ := hlet'.symm
  -- the values of the two children
  have hvk : (sourceTiling p).v ((sourceTiling p).A q - (sourceTiling p).dq i) =
      p.perronData.lam * p.expanding.value q.val -
        (((pσ p b).take k).map p.perronData.omega_dual).sum := by
    have h := value_child p q.val (pσ p b) k
    have : (sourceTiling p).v ((sourceTiling p).A q - (sourceTiling p).dq i) =
        p.expanding.value (rationalBetaMul (p.ring) q.val -
          rationalizeZVector (p.ring).rank
            (wordPowerBasisVector (p.ring).rank p.weight ((pσ p b).take k))) := by
      show p.expanding.value (ratAct (sourceCompanion p) q.val - digitQ p e) = _
      rw [← rationalBetaMul_eq_ratAct]
      unfold digitQ
      rw [← hpre]
    rw [this]; exact h
  obtain ⟨hp1g, hp10, hp11⟩ := hp1
  have hvj : p.expanding.value p1.1 =
      p.perronData.lam * p.expanding.value q.val -
        (((pσ p b).take j).map p.perronData.omega_dual).sum := by
    rw [hj1]; exact value_child p q.val (pσ p b) j
  have hjk : j = k := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hm := sumω_take_mono p (pσ p b) (Nat.succ_le_of_lt hlt) hklt.le
      rw [sumω_take_succ p (pσ p b) j hj] at hm
      have hw : p.expanding.value p1.1 < p.perronData.omega_dual
          ((pσ p b).get ⟨j, hj⟩) := by rw [hj2] at hp11; exact hp11
      linarith
    · have hm := sumω_take_mono p (pσ p b) (Nat.succ_le_of_lt hgt) hj.le
      rw [sumω_take_succ p (pσ p b) k hklt] at hm
      have hw : (sourceTiling p).v ((sourceTiling p).A q - (sourceTiling p).dq i) <
          p.perronData.omega_dual ((pσ p b).get ⟨k, hklt⟩) := by
        have := h1
        rw [show (sourceTiling p).w ((sourceTiling p).letter i) =
          p.perronData.omega_dual e.letter from rfl, hlet] at this
        exact this
      linarith
  subst hjk
  have hfst := (sourceTiling p).pmap_fst (q, b) hG
  have hsnd := (sourceTiling p).pmap_snd (q, b) hG
  apply Prod.ext
  · show p1.1 = ((sourceTiling p).pmap (q, b)).1.val
    rw [hfst]
    show p1.1 = ratAct (sourceCompanion p) q.val - digitQ p e
    rw [hj1, ← rationalBetaMul_eq_ratAct]
    unfold digitQ
    rw [hpre]
  · show p1.2 = ((sourceTiling p).pmap (q, b)).2
    rw [hsnd, hj2]
    show _ = e.letter
    rw [hlet]

/-- The exact Property (F) condition for the source (MT Definition 9.3). -/
abbrev PropertyF (p : SourceData) : Prop :=
  exactGammaStates p.ring p.sigma (finAlphabetTable p.N) p.weight p.perronData p.expanding =
    ⋃ m : ℕ, (GammaLastChild.gammaDual p.sigma p.ring (finAlphabetTable p.N)
      p.weight p.perronData p.expanding)^[m]
        (Foundations.RauzySubstitutionCombinatorics.lowerFaces
          (0 : QCoordinateState p.rel.length))

theorem zero_mem_gamma (p : SourceData) (c : Fin p.N) :
    ((0 : QCoordinateState p.rel.length), c) ∈ exactGammaStates (p.ring) (pσ p)
      (finAlphabetTable p.N) p.weight p.perronData p.expanding := by
  refine ⟨(sourceLocalizedGroup p).zero_mem, ?_, ?_⟩
  · simp
  · show p.expanding.value 0 < _
    rw [map_zero]; exact p.perronData.omega_dual_pos c

theorem dual_iter_subset_gamma (p : SourceData) (m : ℕ) :
    (GammaLastChild.gammaDual (pσ p) (p.ring)
      (finAlphabetTable p.N) p.weight p.perronData p.expanding)^[m]
        (Foundations.RauzySubstitutionCombinatorics.lowerFaces (0 : QCoordinateState p.rel.length)) ⊆
      exactGammaStates (p.ring) (pσ p) (finAlphabetTable p.N) p.weight
        p.perronData p.expanding := by
  intro x hx
  cases m with
  | zero =>
    obtain ⟨x1, c⟩ := x
    have : x1 = 0 := hx
    subst this
    exact zero_mem_gamma p c
  | succ m =>
    rw [Function.iterate_succ_apply'] at hx
    exact hx.1

theorem chain_of_F (p : SourceData) (m : ℕ) :
    ∀ (x : QCoordinateState p.rel.length) (b : Fin p.N),
      (x, b) ∈ (GammaLastChild.gammaDual (pσ p) (p.ring)
        (finAlphabetTable p.N) p.weight p.perronData p.expanding)^[m]
          (Foundations.RauzySubstitutionCombinatorics.lowerFaces (0 : QCoordinateState p.rel.length)) →
      ∀ q : PQ p, q.val = x → ∃ n, (((sourceTiling p).pmap^[n]) (q, b)).1 = 0 := by
  induction m with
  | zero =>
    intro x b hx q hq
    have : x = 0 := hx
    subst this
    refine ⟨0, ?_⟩
    exact Subtype.ext hq
  | succ m ih =>
    intro x b hx q hq
    rw [Function.iterate_succ_apply'] at hx
    obtain ⟨hΓ, p1, hp1S, hrel⟩ := hx
    have hG : (q, b) ∈ (sourceTiling p).Gam := by
      obtain ⟨_, h0, h1⟩ := hΓ
      subst hq
      exact ⟨h0, h1⟩
    have hp1Γ := dual_iter_subset_gamma p m hp1S
    have hrel' : GammaLastChild.childRel (pσ p) (p.ring) p.weight
        (q.val, b) p1 := by subst hq; exact hrel
    have hp1eq := pmap_eq_of_child p q b hG p1 hrel' hp1Γ
    obtain ⟨n, hn⟩ := ih p1.1 p1.2 hp1S ((sourceTiling p).pmap (q, b)).1 (by
      rw [hp1eq])
    refine ⟨n + 1, ?_⟩
    rw [Function.iterate_succ_apply]
    have : (((sourceTiling p).pmap (q, b)).1, ((sourceTiling p).pmap (q, b)).2) =
        (sourceTiling p).pmap (q, b) := rfl
    have hp1b : p1.2 = ((sourceTiling p).pmap (q, b)).2 := by rw [hp1eq]
    rw [hp1b] at hn
    rw [← this]
    exact hn

theorem chains_of_propertyF (p : SourceData) (hF : PropertyF p) :
    ∀ r ∈ (sourceTiling p).Gam, ∃ n, (((sourceTiling p).pmap^[n]) r).1 = 0 := by
  rintro ⟨q, b⟩ hr
  have hΓ : (q.val, b) ∈ exactGammaStates (p.ring) (pσ p)
      (finAlphabetTable p.N) p.weight p.perronData p.expanding :=
    ⟨q.property, hr.1, hr.2⟩
  have hF' : exactGammaStates (p.ring) (pσ p)
      (finAlphabetTable p.N) p.weight p.perronData p.expanding =
      ⋃ m : ℕ, (GammaLastChild.gammaDual (pσ p) (p.ring)
        (finAlphabetTable p.N) p.weight p.perronData p.expanding)^[m]
          (Foundations.RauzySubstitutionCombinatorics.lowerFaces
            (0 : QCoordinateState p.rel.length)) := hF
  rw [hF'] at hΓ
  obtain ⟨m, hm⟩ := Set.mem_iUnion.1 hΓ
  exact chain_of_F p m q.val b hm q rfl

/-- **Multiplicity one from the per-row certificate**: Property (F) together with first-letter
coincidence. -/
theorem pmult_eq_one (p : SourceData) (hF : PropertyF p) (hH : HeadCoincides p) :
    pmult p = 1 := by
  have off_one :=
    Foundations.Substitutions.ComponentActions.all_off_degree_one_of_seed_coverage
      (sourceTiling p)
    {r : PQ p × Fin p.N | r.1 = 0}
    (by
      rintro ⟨q, b⟩ hq
      have hq0 : q = 0 := hq
      subst hq0
      rw [pmap_zero]; rfl)
    (chains_of_propertyF p hF)
    (by
      rintro ⟨q, a⟩ hq ⟨q', a'⟩ hq'
      have hq0 : q = 0 := hq
      have hq0' : q' = 0 := hq'
      subst hq0; subst hq0'
      obtain ⟨n, hn⟩ := hH a a'
      exact ⟨n, by rw [pmap_zero_iter, pmap_zero_iter, hn]⟩)
  obtain ⟨z, _, hzo⟩ := (sourceTiling p).exists_good_off
  rw [pmult_eq p z hzo, off_one z hzo]

/-- **A genuine tiling, per row.**  For a source satisfying Property (F) and
first-letter coincidence, the Γ-translated MT subtiles tile the relative representation space:
covering, local finiteness, exact multiplicity one off the tile frontiers, and pairwise disjoint
interiors. -/
theorem source_tiling_of_certificate (p : SourceData) (hF : PropertyF p)
    (hH : HeadCoincides p) :
    (sourceMultipleTilingBlock p).multiplicity = 1 ∧
      (∀ x ∈ offBoundary (sourceMultipleTilingBlock p).pieces
          (sourceMultipleTilingBlock p).translations,
        tileCoverCount (sourceMultipleTilingBlock p).pieces
          (sourceMultipleTilingBlock p).translations x = 1) ∧
      ∀ q₁ ∈ (sourceMultipleTilingBlock p).translations,
        ∀ q₂ ∈ (sourceMultipleTilingBlock p).translations, q₁ ≠ q₂ →
          Disjoint (interior (translatedTile ((sourceMultipleTilingBlock p).pieces q₁.2) q₁.1))
            (interior (translatedTile ((sourceMultipleTilingBlock p).pieces q₂.2) q₂.1)) := by
  have hm : (sourceMultipleTilingBlock p).multiplicity = 1 := pmult_eq_one p hF hH
  refine ⟨hm, fun x hx => ?_, (sourceMultipleTilingBlock p).tiling_of_multiplicity_one hm⟩
  rw [(sourceMultipleTilingBlock p).exactMultiplicity x hx, hm]

end Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge
