import Foundations.Substitutions.Evolution.PhaseEntry

/-! First entry of the original schedule into the set of exact solutions
of the ordered, refined latest-arrival equations. -/
namespace Foundations.Substitutions.Evolution.RefinementWindow
open Foundations.FirstEntryCarrier
noncomputable section

def offer (cut date : ℝ) (s : Option ℝ) : ℝ :=
  match s with
  | none => cut
  | some elapsed => date - elapsed

def latest (cut date : ℝ) (t : ℕ) : List Block → ℝ
  | [] => cut
  | w::ws => max (offer cut date (loss t w)) (latest cut date t ws)

theorem latest_spec {cut date : ℝ} (live : cut < date) (t : ℕ)
    (ws : List Block) (ok : ∀ w ∈ ws, legal w) :
    latest cut date t ws ≤ date ∧
      (latest cut date t ws = date ↔ ∃ w ∈ ws, loss t w = some 0) := by
  induction ws with
  | nil => simp [latest,live.le,live.ne]
  | cons w ws ih =>
    obtain ⟨l,h⟩ := ih (fun a ha => ok a (List.mem_cons_of_mem _ ha))
    have one : offer cut date (loss t w) ≤ date ∧
        (offer cut date (loss t w) = date ↔ loss t w = some 0) := by
      cases e : loss t w with
      | none => simp [offer,live.le,live.ne]
      | some a =>
        have p := (loss_spec t w (ok w (by simp))).1 a e
        simp [offer,p]
    rw [latest]
    refine ⟨max_le one.1 l,?_⟩
    constructor
    · intro hit
      rcases le_total (offer cut date (loss t w)) (latest cut date t ws) with e|e
      · rw [max_eq_right e] at hit
        obtain ⟨v,hv,eq⟩ := h.mp hit
        exact ⟨v,List.mem_cons_of_mem _ hv,eq⟩
      · rw [max_eq_left e] at hit
        exact ⟨w,by simp,one.2.mp hit⟩
    · rintro ⟨v,hv,eq⟩
      rcases List.mem_cons.mp hv with rfl|m
      · rw [one.2.mpr eq,max_eq_left l]
      · rw [h.mpr ⟨v,m,eq⟩,max_eq_right one.1]

def preserves (clock : ℕ → ℝ) (t : ℕ) : Set Sheet :=
  {l | ∀ s ∈ l, t < s.1 → latest (clock t) (clock s.1) t s.2 = clock s.1}

theorem clock_iff (clock : ℕ → ℝ) (ordered : StrictMono clock)
    (l : Sheet) (ok : ∀ r ∈ l, ∀ w ∈ r.2, legal w) (t : ℕ) :
    l ∈ preserves clock t ↔ firstCompatible l ≤ t := by
  rw [← exact_iff t l ok]
  constructor
  · intro h r hr lt
    exact (latest_spec (ordered lt) _ _ (ok r hr)).2.mp (h r hr lt)
  · intro h r hr lt
    exact (latest_spec (ordered lt) _ _ (ok r hr)).2.mpr (h r hr lt)

theorem clock_first (clock : ℕ → ℝ) (ordered : StrictMono clock)
    (l : Sheet) (ok : ∀ r ∈ l, ∀ w ∈ r.2, legal w) :
    l ∈ firstEntry (preserves clock) (firstCompatible l) := by
  refine ⟨(clock_iff clock ordered l ok _).mpr le_rfl,?_⟩
  intro h
  obtain ⟨i,e⟩ := Set.mem_iUnion.mp h
  exact i.isLt.not_ge ((clock_iff clock ordered l ok _).mp e)

theorem later_compatible (clock : ℕ → ℝ) (ordered : StrictMono clock)
    (l : Sheet) (ok : ∀ r ∈ l, ∀ w ∈ r.2, legal w)
    {t s : ℕ} (h : l ∈ preserves clock t) (le : t ≤ s) :
    l ∈ preserves clock s :=
  (clock_iff clock ordered l ok _).mpr (((clock_iff clock ordered l ok _).mp h).trans le)

end
end Foundations.Substitutions.Evolution.RefinementWindow
