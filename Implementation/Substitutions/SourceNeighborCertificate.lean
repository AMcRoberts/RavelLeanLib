import Implementation.Substitutions.SourceNeighborGlue
import Implementation.Substitutions.SourceTilingBlock

/-!
# The neighbor-graph certificate of the Parry tiling from the executable check
-/

namespace Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge

open Implementation.Substitutions Foundations.Substitutions
open Foundations.RauzyTiling
open Foundations.FiniteAdelicCarrier.Executable Foundations.Spectral.BetaPrimary
open Foundations.Spectral Foundations.Spectral.RationalLyapunov
open Foundations.Substitutions.Dynamics Foundations.WordSubstitution
open Foundations.Substitutions.Geometry.ExactGamma
open Foundations.Substitutions.Geometry.AdelicRepresentation.GeometricRealization
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Classical in
/-- The listed vertices as a finite set of elements of `Q × B × B`. -/
noncomputable def zFin (p : ParrySourceParam) (Z : List (NVert p.1 p.scan.N)) :
    Finset (PQ p × Fin p.scan.N × Fin p.scan.N) :=
  (Z.filterMap fun v => if h : v.1 ∈ sourceLocalizedGroup p then some (⟨v.1, h⟩, v.2) else none).toFinset

theorem mem_zFin (p : ParrySourceParam) (Z : List (NVert p.1 p.scan.N))
    (w : PQ p × Fin p.scan.N × Fin p.scan.N) : w ∈ zFin p Z ↔ (w.1.val, w.2) ∈ Z := by
  classical
  unfold zFin
  rw [List.mem_toFinset, List.mem_filterMap]
  constructor
  · rintro ⟨v, hv, hw⟩
    by_cases h : v.1 ∈ sourceLocalizedGroup p
    · rw [dif_pos h] at hw
      have := Option.some.inj hw
      rw [← this]; exact hv
    · rw [dif_neg h] at hw; exact absurd hw (by simp)
  · intro h
    refine ⟨(w.1.val, w.2), h, ?_⟩
    rw [dif_pos w.1.property]

theorem nbTarget_val (p : ParrySourceParam) (d : PQ p) (e e' : pE p) :
    (((sourceTiling p).nbTarget d e e').1 : QCoordinateState p.1.length) =
      invβ p.1 (d.val + digitQc p ((pL p).get e') - digitQc p ((pL p).get e)) := by
  show (((pA p).symm (d + pdq p e' - pdq p e) : PQ p) : QCoordinateState p.1.length) = _
  rw [pA_symm_val]
  rfl

theorem edgeTarget_eq (p : ParrySourceParam) (w : PQ p × Fin p.scan.N × Fin p.scan.N) (e e' : pE p) :
    edgeTarget (w.1.val, w.2) (⟨pletter p e, pparent p e, digitQc p ((pL p).get e)⟩ : NEdge p.1 p.scan.N)
        ⟨pletter p e', pparent p e', digitQc p ((pL p).get e')⟩ =
      (((sourceTiling p).nbTarget w.1 e e').1.val, ((sourceTiling p).nbTarget w.1 e e').2) := by
  unfold edgeTarget
  rw [nbTarget_val]
  rfl

theorem closed_of_check (p : ParrySourceParam) (D : NeighborData p) {ρ : ℚ} (hρD : D.ρ = ρ)
    (hρ : ∀ b (x : PT p), x ∈ ptile p b → ‖x.val.1‖ ≤ (ρ : ℝ))
    (hcl : closureOKWithExtraEmpty (edgesOf p) (pO p) D.ρ localizedFractionOutside D.Z = true)
    (w : PQ p × Fin p.scan.N × Fin p.scan.N) (hw : w ∈ zFin p D.Z) (e e' : pE p)
    (h1 : (sourceTiling p).letter e = w.2.1) (h2 : (sourceTiling p).letter e' = w.2.2) :
    (sourceTiling p).nbTarget w.1 e e' ∈ zFin p D.Z ∨
      (sourceTiling p).contact ((sourceTiling p).nbTarget w.1 e e').1
        ((sourceTiling p).nbTarget w.1 e e').2.1 ((sourceTiling p).nbTarget w.1 e e').2.2 = ∅ := by
  have hv := (mem_zFin p D.Z w).1 hw
  unfold closureOKWithExtraEmpty at hcl
  have := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 hcl _ hv) _
    ((mem_edgesOf p _).2 ⟨e, rfl⟩)) _ ((mem_edgesOf p _).2 ⟨e', rfl⟩)
  simp only [matVert_eq] at this
  rw [edgeTarget_eq] at this
  have hg : edgeGuard (w.1.val, w.2) (⟨pletter p e, pparent p e, digitQc p ((pL p).get e)⟩ : NEdge p.1 p.scan.N)
      ⟨pletter p e', pparent p e', digitQc p ((pL p).get e')⟩ = true := by
    unfold edgeGuard
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨h1, h2⟩
  rw [hg] at this
  simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, List.contains_eq_any_beq, List.any_eq_true,
    beq_iff_eq] at this
  rcases this with ⟨v', hv', hv'e⟩ | hE
  · left
    rw [mem_zFin]
    rw [hv'e]; exact hv'
  · right
    rcases hE with hE | hF
    · exact contact_empty_of_emptyTest p (ρ := ρ) hρ _ _ _ (by rw [← hρD]; exact hE)
    · exact contact_empty_of_localizedFractionOutside p _ _ _ hF

/-- The weight function on vertices. -/
def uFun (p : ParrySourceParam) (D : NeighborData p) (w : PQ p × Fin p.scan.N × Fin p.scan.N) : ℚ :=
  D.u.getD (D.Z.idxOf (w.1.val, w.2)) 0

theorem nbSum_eq_outSum (p : ParrySourceParam) (D : NeighborData p)
    (w : PQ p × Fin p.scan.N × Fin p.scan.N) :
    (sourceTiling p).nbSum (zFin p D.Z) (uFun p D) w =
      outSum (edgesOf p) D.Z D.u (w.1.val, w.2) := by
  classical
  unfold SelfReplicatingTiling.nbSum outSum
  simp only [matVert_eq]
  rw [edgesOf_eq]
  simp only [List.map_map, Function.comp_def]
  rw [← Fin.sum_univ_def]
  simp only [← Fin.sum_univ_def]
  simp only [Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases hP : (sourceTiling p).letter e = w.2.1
  · simp only [hP, if_true]
    refine Finset.sum_congr rfl fun e' _ => ?_
    have hguard : edgeGuard (w.1.val, w.2) (⟨pletter p e, pparent p e, digitQc p ((pL p).get e)⟩ : NEdge p.1 p.scan.N)
        ⟨pletter p e', pparent p e', digitQc p ((pL p).get e')⟩ =
        decide ((sourceTiling p).letter e' = w.2.2) := by
      unfold edgeGuard
      have : pletter p e = w.2.1 := hP
      simp [this]
      rfl
    rw [hguard, edgeTarget_eq]
    by_cases hl : (sourceTiling p).letter e' = w.2.2
    · simp only [hl, decide_true, if_true]
      by_cases hz : (sourceTiling p).nbTarget w.1 e e' ∈ zFin p D.Z
      · have hz' := (mem_zFin p D.Z _).1 hz
        simp [hz, hz', uFun]
      · have hz' : ¬ ((((sourceTiling p).nbTarget w.1 e e').1.val, ((sourceTiling p).nbTarget w.1 e e').2) ∈ D.Z) :=
          fun h => hz ((mem_zFin p D.Z _).2 h)
        simp [hz, hz']
    · simp [hl]
  · simp only [hP, if_false]
    symm
    apply Finset.sum_eq_zero
    intro e' _
    have : ¬ (pletter p e = w.2.1) := hP
    simp [edgeGuard, this]

theorem neighborCheck_sound (p : ParrySourceParam) (D : NeighborData p)
    (hc : neighborCheck p D = true) : Nonempty (sourceTiling p).NeighborCertificate := by
  classical
  simp only [neighborCheck,Bool.and_eq_true,and_assoc] at hc
  obtain ⟨hcon,hdigits,hrad,hbox,hstrip,hgraph⟩ := hc
  have hstart := chkStrip_sound p D hstrip
  have hrad' := of_decide_eq_true hrad
  have hρ := tile_sup_of_check p D.K D.bnd D.a D.θ D.ρ hcon hdigits hrad'.1 hrad'.2
  simp only [chkGraph,Bool.and_eq_true,and_assoc] at hgraph
  obtain ⟨hclosed,hdrift,hs⟩ := hgraph
  have hs' := (posTest_iff (pO p) p.domain (pO_correct p) _).1 hs
  rw [qeval_sub,qeval_mulβ p.pos p.domain.β p.domain.root,qeval_qone p.pos,qeval_smul,
    qeval_qone p.pos,mul_one,mul_one] at hs'
  refine ⟨{
    Z := zFin p D.Z
    empty := fun w => (sourceTiling p).contact w.1 w.2.1 w.2.2 = ∅
    empty_spec := fun _ h => h
    closed := closed_of_check p D rfl hρ hclosed
    u := uFun p D
    u_pos := ?_
    s := D.s
    s_lt := ?_
    drift := ?_
    start := ?_ }⟩
  · intro w hw
    exact (driftOK_sound _ _ _ _ hdrift _ ((mem_zFin p D.Z w).1 hw)).1
  · change (D.s : ℝ) < p.domain.β
    linarith
  · intro w hw
    rw [nbSum_eq_outSum]
    exact (driftOK_sound _ _ _ _ hdrift _ ((mem_zFin p D.Z w).1 hw)).2
  · intro q q' b b' hq0 hq1 hq'0 hq'1 hne
    let d := q'-q
    by_cases hempty : (sourceTiling p).contact d b b' = ∅
    · exact Or.inr hempty
    have hproj := source_contact_coord_le p hρ d b b' hempty
    simp only [chkBox,Bool.and_eq_true,decide_eq_true_eq,and_assoc] at hbox
    obtain ⟨_,hPlow,hP,hRb,hEb,hB⟩ := hbox
    have hP' := (nonnegTest_iff (pO p) p.domain (pO_correct p) _).1 hP
    rw [qeval_sub,qeval_derivq,qeval_smul,qeval_qone p.pos,mul_one] at hP'
    have hrb : ∀ i, |principalRight p.domain i| ≤ (D.Rb : ℝ) := by
      intro i
      have hi := List.all_eq_true.1 hRb i (List.mem_finRange i)
      simp only [absLeOne, Bool.and_eq_true] at hi
      have h := absLeOne_sound p _ _ hi.1 hi.2
      rwa [qeval_rq] at h
    have heb : ∀ a, |qeval p.domain.β (wvec p a)| ≤ (D.Eb : ℝ) := by
      intro a
      have ha := List.all_eq_true.1 hEb a (List.mem_finRange a)
      simp only [absLeOne, Bool.and_eq_true] at ha
      exact absLeOne_sound p _ _ ha.1 ha.2
    have hv := height_bound p D.Eb heb q q' b b' ⟨hq0,hq1⟩ ⟨hq'0,hq'1⟩
    have hbound : ∀ i, |(d.val i : ℝ)| ≤ (D.B : ℝ) := by
      intro i
      have h := source_coord_box p hrb (Plow := (D.Plow : ℝ))
        (by exact_mod_cast hPlow) (by linarith) d hproj hv i
      have hb : 2*(D.ρ : ℝ)+(D.Eb : ℝ)*D.Rb/D.Plow ≤ (D.B : ℝ) := by exact_mod_cast hB
      exact h.trans hb
    choose z hz using pQ_int_of_nonempty_contact p d b b' hempty
    have hzi : ∀ i, |z i| ≤ (D.B : ℤ) := by
      intro i
      have h := hbound i
      rw [hz i] at h
      exact_mod_cast h
    let l := List.ofFn z
    have hl : l ∈ intBox p.1.length D.B := by
      apply mem_intBox
      · simp [l]
      · intro x hx
        obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
        exact hzi i
    have heq : listToQV p.1 l = d.val := by
      funext i
      simp [listToQV,l,hz i,List.getD_eq_getElem?_getD]
    rw [chkStart_eq_uncached] at hstart
    have hrow := List.all_eq_true.1 hstart l hl
    rw [heq] at hrow
    simp only [Bool.or_eq_true] at hrow
    rcases hrow with hE | hrow
    · exact Or.inr (contact_empty_of_emptyTest p hρ d b b' hE)
    · have hb := List.all_eq_true.1 (List.all_eq_true.1 hrow b (List.mem_finRange b)) b'
        (List.mem_finRange b')
      have hlic := windowLicense_of_windows p q q' b b' ⟨hq0,hq1⟩ ⟨hq'0,hq'1⟩
      change windowLicense p d.val b b' = true at hlic
      simp only [hlic, Bool.not_true, Bool.false_or] at hb
      rw [Bool.or_eq_true] at hb
      rcases hb with hdiag | hlisted
      · have hh := of_decide_eq_true hdiag
        have hd : d = 0 := Subtype.ext hh.1
        have hqq : q = q' := (sub_eq_zero.1 hd).symm
        exact False.elim (hne.elim (fun h => h hqq) (fun h => h hh.2))
      · exact Or.inl ((mem_zFin p D.Z _).2 (by simpa [d] using hlisted))

theorem pmult_eq_one_of_neighborCheck (p : ParrySourceParam) (D : NeighborData p)
    (hc : neighborCheck p D = true) : pmult p = 1 := by
  obtain ⟨C⟩ := neighborCheck_sound p D hc
  obtain ⟨x,hx⟩ := (sourceTiling p).exists_good_off
  exact (pmult_eq p x hx.2).trans
    (SelfReplicatingTiling.NeighborCertificate.degree_eq_one (sourceTiling p) C x hx.2)

/-- Accepted contact-graph data gives exact multiplicity one off tile frontiers,
without a Property (F) assumption. -/
theorem source_exactMultiplicity_one_of_neighborCheck (p : ParrySourceParam)
    (D : NeighborData p) (hc : neighborCheck p D = true) :
    ∀ x ∈ offBoundary (sourceMultipleTilingBlock p).pieces
        (sourceMultipleTilingBlock p).translations,
      tileCoverCount (sourceMultipleTilingBlock p).pieces
        (sourceMultipleTilingBlock p).translations x = 1 := by
  intro x hx
  rw [(sourceMultipleTilingBlock p).exactMultiplicity x hx]
  exact pmult_eq_one_of_neighborCheck p D hc

/-- The interiors of distinct translated tiles are disjoint after acceptance. -/
theorem source_disjoint_interiors_of_neighborCheck (p : ParrySourceParam)
    (D : NeighborData p) (hc : neighborCheck p D = true) :
    ∀ q₁ ∈ (sourceMultipleTilingBlock p).translations,
      ∀ q₂ ∈ (sourceMultipleTilingBlock p).translations, q₁ ≠ q₂ →
        Disjoint (interior (translatedTile ((sourceMultipleTilingBlock p).pieces q₁.2) q₁.1))
          (interior (translatedTile ((sourceMultipleTilingBlock p).pieces q₂.2) q₂.1)) := by
  exact (sourceMultipleTilingBlock p).tiling_of_multiplicity_one
    (pmult_eq_one_of_neighborCheck p D hc)

end Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge
