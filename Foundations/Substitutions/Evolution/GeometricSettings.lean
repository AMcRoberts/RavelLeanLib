import Foundations.Substitutions.Evolution.InternalObserver
import Foundations.Substitutions.Evolution.PeakStatistics

/-! Two incomparable successors of a common cell. A transverse face
is selected exactly when it is already open just before common emission.
The readout is the selected port's native carrier survival. -/
namespace Foundations.Substitutions.Evolution.GeometricSettings
open CausalSectors BoundaryClock AncestryMemory PeakStatistics
open PisotSpec PisotSpec.NonunitReturnSeparation
noncomputable section
variable {n : ℕ} {S : Finset (Addr n)} {u : Fin n → ℝ}
  {σ : Subst n} {β : ℝ}

def wing (x : Addr n) (i : Fin n) := x + Pi.single i (1:ℤ)
def side (x : Addr n) (i k : Fin n) := wing x i - Pi.single k (1:ℤ)

theorem incomparable (x : Addr n) {i j : Fin n} (diff : i ≠ j) :
    ¬ wing x i ≤ wing x j := by
  intro h
  have hi := h i
  simp [wing,diff] at hi

def setting (S : Finset (Addr n)) (u : Fin n → ℝ) (x : Addr n) (i k : Fin n) : Prop :=
  side x i k ∉ S ∨ date S u (side x i k) < date S u x

/-- An exterior face is present in the seed but carries no emitted mark. -/
def survives (S : Finset (Addr n)) (u : Fin n → ℝ)
    (x : Addr n) (i k : Fin n) (choice : Prop) : Prop := by
  classical
  exact if choice then side x i k ∈ S ∧
      date S u (side x i k) + u k = date S u (wing x i)
    else date S u x + u i = date S u (wing x i)

theorem local_response (det : σ.mat.det ≠ 0) (pol : IsPisotPoly σ.mat.charpoly β)
    (cost : σ.LengthVec β u) (x : Addr n) (i k : Fin n)
    (hx : x ∈ S) (hw : wing x i ∈ S) (hs : side x i k ∈ S) (choice : Prop)
    [Decidable choice] :
    survives S u x i k choice ↔
      origin S u (wing x i) = origin S u (if choice then side x i k else x) := by
  classical
  by_cases v : choice
  · simp only [survives,if_pos v,hs,true_and]
    exact eq_comm.trans (InternalObserver.branch det pol cost hs hw k
      (sub_add_cancel (wing x i) (Pi.single k 1)).symm).symm
  · simp only [survives,if_neg v]
    exact eq_comm.trans (InternalObserver.branch det pol cost hx hw i rfl).symm

def pair (S : Finset (Addr n)) (u : Fin n → ℝ) (i j k l : Fin n) (x : Addr n) :=
  (setting S u x i k, setting S u x j l)

theorem root_setting {x : Addr n} (hx : x ∈ S) (zero : history S u x = 0)
    (i k : Fin n) (interior : side x i k ∈ S) : ¬ setting S u x i k := by
  have d := history_date u hx
  rw [zero] at d
  have dz : date S u x = 0 := by simpa [observedLength] using d.symm
  exact fun h => (date_legal S u).1 _ interior |>.not_gt
    (dz ▸ h.resolve_left (not_not.mpr interior))

/-- The zero history forces both settings off on the interior ensemble.
One such launch and any other setting disprove independence of the common
mark and the actual setting pair, without using either output. -/
theorem dependent {I : Type*} [Fintype I] (launch : I → Addr n)
    (i j k l : Fin n) (inside : ∀ v, launch v ∈ S ∧
       side (launch v) i k ∈ S ∧ side (launch v) j l ∈ S)
    (a b : I) (root : launch a ∈ Roots S)
    (other : setting S u (launch b) i k ∨ setting S u (launch b) j l) :
    ¬ Independent (fun v => history S u (launch v))
      (fun v => pair S u i j k l (launch v)) := by
  classical
  let L := fun v => history S u (launch v)
  let C := fun v => pair S u i j k l (launch v)
  intro h
  have e := h 0 (C b)
  have empty : (Finset.univ.filter (fun v => L v = 0 ∧ C v = C b)) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨_,z,s⟩ := Finset.mem_filter.mp hv
    obtain ⟨m,r,t⟩ := inside v
    have f := root_setting m (show history S u (launch v) = 0 from z) i k r
    have g := root_setting m (show history S u (launch v) = 0 from z) j l t
    have eq : pair S u i j k l (launch v) = pair S u i j k l (launch b) := s
    rcases other with h1 | h2
    · exact f ((congrArg Prod.fst eq).mpr h1)
    · exact g ((congrArg Prod.snd eq).mpr h2)
  have ec : (Finset.univ.filter (fun v => L v = 0 ∧ C v = C b)).card * Fintype.card I =
    (Finset.univ.filter (fun v => L v = 0)).card * (Finset.univ.filter (fun v => C v = C b)).card := by
    convert e using 1 <;> congr 3
  rw [empty,Finset.card_empty,zero_mul] at ec
  have pa : 0 < (Finset.univ.filter (fun v => L v = 0)).card :=
    Finset.card_pos.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,root_history root u⟩⟩
  have pb : 0 < (Finset.univ.filter (fun v => C v = C b)).card :=
    Finset.card_pos.mpr ⟨b,by simp⟩
  exact (Nat.mul_pos pa pb).ne ec

/-- Finite equal-count correlations cannot attain the irrational value
exactly. This says nothing about convergence in the growing window. -/
theorem count_score (a b c d : ℚ) :
    ((a+b+c-d : ℚ) : ℝ) ≠ 2 * Real.sqrt 2 := by
  intro h
  exact irrational_sqrt_two ⟨(a+b+c-d)/2,by rw [Rat.cast_div, h]; norm_num⟩
/-- The earlier opening cannot win when its travel duration is shorter.
Consequently one of the two switch positions always has zero survival. -/
theorem blocked (i k : Fin n) (diff : u i ≠ u k) :
    ∃ bit : Prop, ∀ (V : Finset (Addr n)) (x : Addr n), x ∈ V → wing x i ∈ V →
      (setting V u x i k ↔ bit) → ¬survives V u x i k bit := by
  classical
  rcases lt_or_gt_of_ne diff with h|h
  · refine ⟨False,fun V x hx hw e => ?_⟩
    have off : ¬ setting V u x i k := e.not.mpr not_false
    unfold setting at off
    push Not at off
    have edge : side x i k + Pi.single k 1 = wing x i := sub_add_cancel _ _
    have le := (date_legal V u).2 _ off.1 k (edge.symm ▸ hw)
    rw [edge] at le
    simp only [survives,if_neg not_false]
    linarith [off.2]
  · refine ⟨True,fun V x hx hw e => ?_⟩
    have on := e.mpr trivial
    simp only [survives,if_pos trivial]
    rintro ⟨mem,eq⟩
    have lt := on.resolve_left (not_not.mpr mem)
    have le := (date_legal V u).2 x hx i hw
    change date V u x + u i ≤ date V u (wing x i) at le
    linarith

/-- Different native axes force the blocked setting for Pisot lengths. -/
theorem native_blocked (det : σ.mat.det ≠ 0) (pol : IsPisotPoly σ.mat.charpoly β)
    (cost : σ.LengthVec β u) (i k : Fin n) (ne : i ≠ k) :
    ∃ bit : Prop, ∀ (V : Finset (Addr n)) (x : Addr n), x ∈ V → wing x i ∈ V →
      (setting V u x i k ↔ bit) → ¬survives V u x i k bit := by
  apply blocked
  intro equal
  have e : observedLength u ((0:Addr n) + Pi.single i 1) =
           observedLength u ((0:Addr n) + Pi.single k 1) := by
    rw [weight_step,weight_step,equal]
  have at_i := congrFun (RefinementClock.time_injective det pol cost e) i
  simp [ne] at at_i

/-- A joint sign table for a single setting cell, ordered ++,+−,−+,−−. -/
structure Cell where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  pa : 0 ≤ a
  pb : 0 ≤ b
  pc : 0 ≤ c
  pd : 0 ≤ d
  total : a+b+c+d=1

def leftMean (z : Cell) := z.a + z.b - z.c - z.d
def rightMean (z : Cell) := z.a - z.b + z.c - z.d
def corr (z : Cell) := z.a - z.b - z.c + z.d

/-- Relabel the blocked Alice input as row zero. Its sign is +1.
The two other cells have a common Alice mean by no-signalling.
No-signalling for Bob determines row zero from those two cells.
Every placement of the single minus sign is bounded. -/
theorem no_signal_bound (a b c d : Cell)
    (fixed₀ : leftMean a = 1) (fixed₁ : leftMean b = 1)
    (alice : leftMean c = leftMean d)
    (bob₀ : rightMean a = rightMean c) (bob₁ : rightMean b = rightMean d) :
    |corr a + corr b + corr c - corr d| ≤ 2 ∧
    |corr a + corr b - corr c + corr d| ≤ 2 ∧
    |corr a - corr b + corr c + corr d| ≤ 2 ∧
    |-corr a + corr b + corr c + corr d| ≤ 2 := by
  have fix (v : Cell) (h : leftMean v = 1) : corr v = rightMean v := by
    unfold leftMean at h
    unfold corr rightMean
    linarith [v.pc,v.pd,v.total]
  rw [fix a fixed₀,fix b fixed₁,bob₀,bob₁]
  unfold leftMean at alice
  unfold rightMean corr
  simp only [abs_le]
  repeat' apply And.intro
  all_goals linarith only [alice,c.pa,c.pb,c.pc,c.pd,c.total,d.pa,d.pb,d.pc,d.pd,d.total]

end
end Foundations.Substitutions.Evolution.GeometricSettings
