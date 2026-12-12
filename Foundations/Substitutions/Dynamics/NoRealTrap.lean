import Foundations.Substitutions.Dynamics.LongLoops

/-! No real trap.

The moments of the long loops span every direction that the length allows, so every
closed chain is slow. The balanced pair that contains the two tiles of a real trap is
closed and not slow. -/

namespace PisotSpec.NoRealTrap

open Matrix Subst NonunitReturnSeparation OrderedSourceRefinement StaggeredReturnFamily
open OrderedResidueSupport OrderedShiftTurns ExposedPairExclusion DigitOccupancy SignedBlockBudget
open NormGapPacking LevelBalance RareJointZero ResetBranching ForkPersistence ForkItinerary TileChains SlowSpan
open UnmatchedDecay RecurrentLoops LongLoops

variable {n : ℕ} {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}

theorem ev_mul_len (f g : Lau n) : ev (observedLength ell) (f*g) =
    ev (observedLength ell) f * ev (fun _ => 1) g + ev (fun _ => 1) f * ev (observedLength ell) g := by
  conv_lhs => rw [expand f, expand g, Finset.sum_mul_sum]
  rw [ev_sum]
  simp only [ev_sum, AddMonoidAlgebra.single_mul_single, ev_single]
  simp only [SlowSpan.ev]
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [length_add]
  push_cast
  ring

theorem ev_mu_len (lengths : sigma.LengthVec beta ell) (k : ℕ) (f : Lau n) :
    ev (observedLength ell) (mu sigma k f) = beta^k * ev (observedLength ell) f := by
  conv_lhs => rw [expand f, map_sum, ev_sum]
  simp only [mu_single, ev_single, length_pow lengths]
  simp only [SlowSpan.ev]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => by ring

theorem ev_mu_one (k : ℕ) (f : Lau n) : ev (fun _ => 1) (mu sigma k f) = ev (fun _ => 1) f := by
  conv_lhs => rw [expand f, map_sum, ev_sum]
  simp only [mu_single, ev_single]
  simp only [SlowSpan.ev]

theorem ev_chain_one (u : List (Fin n)) (D : Fin n → ℤ) (b : Fin n) : ev (fun _ => 1) (chain u D b) = ab u b := by
  induction u generalizing D with
  | nil => simp [chain, ev_zero, ab_nil]
  | cons a u ih =>
    simp only [chain, Pi.add_apply]
    rw [ev_add, ih, ab_cons, Pi.add_apply]
    by_cases h : b = a
    · subst h; rw [Pi.single_eq_same, ev_mon]; simp
    · rw [Pi.single_eq_of_ne h, ev_zero]; simp [h]

theorem obs_expand (φ : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℤ) (E : Fin n → ℤ) :
    observedLength (fun a => observedLength φ (M *ᵥ Pi.single a 1)) E = observedLength φ (M *ᵥ E) := by
  simp only [observedLength, Matrix.mulVec, dotProduct]
  push_cast
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single a]
  · simp; ring
  · intro c _ ne; simp [ne]
  · simp

/-- Moment of an inflated closed chain. -/
theorem moment_infl (lengths : sigma.LengthVec beta ell) (k : ℕ) {X : Fin n → Lau n} (closed : bd X = 0) (φ : Fin n → ℝ) :
    ∑ b, φ b * moment ell (infl sigma k X) b =
      beta^k * ∑ a, observedLength φ ((sigma.mat^k) *ᵥ Pi.single a 1) * moment ell X a := by
  have each (b : Fin n) : moment ell (infl sigma k X) b =
      ∑ a, beta^k * moment ell X a * (ab (sigma.iter k a) b : ℝ) := by
    unfold moment infl
    rw [Finset.sum_apply, ev_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, ev_mul_len, ev_mu_len lengths, ev_mu_one, aug_zero closed, zero_mul, add_zero,
      ev_chain_one]
  have col (a : Fin n) : (sigma.mat^k) *ᵥ Pi.single a 1 = ab (sigma.iter k a) := by
    have := ab_flatMap_iter sigma k [a]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, ab_cons, ab_nil, add_zero] at this
    exact this.symm
  simp only [each, Finset.mul_sum, col, observedLength, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- A largest nonempty family without a common labelled tile. -/
theorem largest_family (letter : Fin n) (hn : 2 ≤ n)
    (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec beta ell) :
    ∃ lo hi S, Family sigma beta ell (fun a b => a = b) lo hi S ∧ S.Nonempty ∧
      ∀ lo' hi' S', Family sigma beta ell (fun a b => a = b) lo' hi' S' → S'.card ≤ S.card := by
  classical
  obtain ⟨K,bound⟩ := family_bound (R := fun a b : Fin n => a = b) letter hn pisot irreducible lengths (fun _ => rfl)
  let Is : ℕ → Prop := fun k => ∃ lo hi S, Family sigma beta ell (fun a b => a = b) lo hi S ∧ S.card = k
  have one : Is 1 := by
    refine ⟨0,ell letter,{(letter,0)},⟨lengths.1 letter,?_,?_⟩,Finset.card_singleton _⟩
    · intro P hP
      rw [Finset.mem_singleton] at hP
      subst hP
      simp [lft, rgt, observedLength]
    · intro P hP Q hQ ne
      rw [Finset.mem_singleton] at hP hQ
      exact absurd (hP.trans hQ.symm) ne
  have le₁ : 1 ≤ K := by
    obtain ⟨lo,hi,S,F,c⟩ := one
    rw [← c]; exact bound lo hi S F
  obtain ⟨lo,hi,S,F,c⟩ : Is (Nat.findGreatest Is K) := Nat.findGreatest_spec (P := Is) le₁ one
  have ge : 1 ≤ Nat.findGreatest Is K := Nat.le_findGreatest le₁ one
  refine ⟨lo,hi,S,F,Finset.card_pos.mp (by omega),fun lo' hi' S' F' => ?_⟩
  rw [c]
  exact Nat.le_findGreatest (bound _ _ _ F') ⟨lo',hi',S',F',rfl⟩

set_option maxHeartbeats 2000000 in
/-- Only the length functional kills the moments of all slow closed chains. -/
theorem only_length (hn : 2 ≤ n)
    (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec beta ell) (φ : Fin n → ℝ)
    (kill : ∀ X, bd X = 0 → Slow sigma beta X → ∑ a, φ a * moment ell X a = 0) : ∃ c : ℝ, φ = c • ell := by
  classical
  have letter : Fin n := ⟨0,by omega⟩
  have expands := pisot.2.1
  have hb := zero_lt_one.trans expands
  obtain ⟨I,fI,H,Bc,Bc0,cutB,decay,fin,_,faithful⟩ := contracted_data sigma letter hn pisot irreducible lengths
  obtain ⟨J,fJ,H₁,θ,θ0,θ1,shrink,split⟩ := full_split sigma letter pisot irreducible lengths
  obtain ⟨⟨B₁,B₁0,hB₁⟩,decay₁⟩ := contraction_data sigma H₁ θ θ0 θ1 shrink
  obtain ⟨lo,hi,S,F,some,largest⟩ := largest_family letter hn pisot irreducible lengths
  -- subtract the length part of the functional
  choose c W ψ W0 hψ rep using fun a : Fin n => split (Pi.single a 1)
  have coord (a : Fin n) (E : Fin n → ℤ) : (E a : ℝ) = c a * observedLength ell E + ψ a E := by
    rw [← rep a E]
    congr 1
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ ne; simp [ne]
    · simp
  let c₀ := ∑ a, φ a * c a
  let φ' : Fin n → ℝ := φ - c₀ • ell
  let Wt := ∑ a, |φ a| * W a
  have Wt0 : 0 ≤ Wt := Finset.sum_nonneg fun a _ => mul_nonneg (abs_nonneg _) (W0 a)
  have small (E : Fin n → ℤ) : |observedLength φ' E| ≤ Wt * ‖H₁ E‖ := by
    have e : observedLength φ' E = ∑ a, φ a * ψ a E := by
      have h₁ : observedLength φ' E = ∑ a, φ a * (E a : ℝ) - c₀ * observedLength ell E := by
        simp only [observedLength, φ', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun a _ => by ring
      rw [h₁]
      simp only [coord _ E, mul_add, Finset.sum_add_distrib, c₀, Finset.sum_mul]
      have : ∑ a, φ a * (c a * observedLength ell E) = ∑ a, φ a * c a * observedLength ell E :=
        Finset.sum_congr rfl fun a _ => by ring
      rw [this]; ring
    rw [e]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simp only [Wt, Finset.sum_mul]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hψ a E) (abs_nonneg _)
  have kill' (X : Fin n → Lau n) (h₁ : bd X = 0) (h₂ : Slow sigma beta X) : ∑ a, φ' a * moment ell X a = 0 := by
    have e : ∑ a, φ' a * moment ell X a = ∑ a, φ a * moment ell X a - c₀ * ∑ a, ell a * moment ell X a := by
      simp only [φ', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [e, kill X h₁ h₂, moment_len ell h₁, mul_zero, sub_zero]
  let roof := ∑ a : Fin n, ell a
  have cap (a : Fin n) : ell a ≤ roof :=
    Finset.single_le_sum (fun b _ => (lengths.1 b).le) (Finset.mem_univ a)
  have roof0 : 0 < roof := (lengths.1 letter).trans_le (cap _)
  obtain ⟨M₁,rows₁⟩ := row_bound S H₁ B₁ (fun m r i => by simpa using hB₁ 0 m r i) (decay₁ 1 one_pos)
  obtain ⟨v,v0,Hv,loops⟩ := loops_exist lengths expands H Bc cutB decay fin F some cap roof0 M₁
  let U : Finset (Tile n) := Finset.univ ×ˢ (fin roof (4*(1+Bc))).toFinset
  have zshift : ∀ A : Tile n, shift 0 A = A := fun A => by simp [shift]
  have vne : v ≠ 0 := by
    rintro rfl
    rw [obs_zero] at v0
    exact lt_irrefl _ v0
  let probe : Fin n → (Fin n → ℝ) → ℝ := fun i ψ => observedLength ψ ((sigma.mat ^ i.1) *ᵥ v)
  have faithful : Foundations.Spectral.UnifiedCarrierGap.FaithfulProbes probe := by
    intro ψ hψ
    have det := orbit_det_ne_zero sigma.mat irreducible v vne
    let A : Matrix (Fin n) (Fin n) ℝ := (orbitMatrix sigma.mat v).map (Int.castRingHom ℝ)
    have detA : A.det ≠ 0 := by
      have : A.det = Int.castRingHom ℝ (orbitMatrix sigma.mat v).det := ((Int.castRingHom ℝ).map_det _).symm
      rw [this]
      simpa using det
    have zero : ψ ᵥ* A = 0 := by
      funext j
      have h := hψ j
      simp only [Matrix.vecMul, dotProduct, Pi.zero_apply, A, Matrix.map_apply, orbitMatrix, probe,
        observedLength] at h ⊢
      simpa using h
    exact Matrix.eq_zero_of_vecMul_eq_zero detA zero
  have collar (i : Fin n) : ∃ r₀ C : ℝ, ∀ q : ℝ, ∃ L : ℝ,
      q ≤ L - r₀ ∧ |probe i φ'| * (L - r₀) ≤ C := by
    obtain ⟨b,hb'⟩ : ∃ b, b = Wt * (1+B₁) := ⟨_,rfl⟩
    have b0 : 0 ≤ b := by rw [hb']; exact mul_nonneg Wt0 (by linarith)
    refine ⟨roof, 2*(b*(observedLength ell v + roof)), fun q => ?_⟩
    let q' := max q 0
    have q'0 : 0 ≤ q' := le_max_right _ _
    let φi : Fin n → ℝ := fun a => observedLength φ' ((sigma.mat^i.1) *ᵥ Pi.single a 1)
    have hφi (E : Fin n → ℤ) : observedLength φi E = observedLength φ' ((sigma.mat^i.1) *ᵥ E) := obs_expand φ' _ E
    obtain ⟨M,a₀,a₁,hM,rowH,far,low,high,A₀,A₁⟩ := loops (roof + q' + observedLength ell v)
    have le : a₀ ≤ a₁ := by linarith
    have gap : a₀ + observedLength ell v ≤ a₁ := by linarith
    obtain ⟨X,hX⟩ : ∃ X, X = loop sigma ell M S v a₀ a₁ := ⟨_,rfl⟩
    have closed : bd X = 0 := by rw [hX]; exact loop_closed lengths expands F cap roof0.le le v0.le low high A₀ A₁
    have rowShift (m : ℕ) (w : Fin n → ℤ) (T : Tile n) : Row sigma m S w T ↔ Row sigma m S 0 (shift w T) := by
      unfold Row; simp only [zshift]
    have zobs := obs_zero ell (n := n)
    have agree₀ : ∀ C, lft ell C ≤ a₀ → a₀ < rgt ell C → (Row sigma M S 0 C ↔ Row sigma M S v C) := fun C h₁ h₂ =>
      agree_row lengths hb F A₀ (by linarith) (by linarith) (by linarith) (by linarith) h₁ h₂
    have agree₁ : ∀ C, lft ell C ≤ a₁ → a₁ < rgt ell C → (Row sigma M S 0 C ↔ Row sigma M S v C) := fun C h₁ h₂ =>
      agree_row lengths hb F A₁ (by linarith) (by linarith) (by linarith) (by linarith) h₁ h₂
    have fine (w : Fin n → ℤ) (hw : ∀ k, ‖H ((sigma.mat^k) *ᵥ w)‖ ≤ 2*(1+Bc)) (k : ℕ) (T₂ C : Tile n)
        (r : Row sigma (M+k) S ((sigma.mat^k) *ᵥ w) T₂) (rC : Row sigma (M+k) S 0 C)
        (h₁ : lft ell C ≤ lft ell T₂) (h₂ : lft ell T₂ < rgt ell C) : shift (-T₂.2) C ∈ U := by
      refine Finset.mem_product.mpr ⟨Finset.mem_univ _,(Set.Finite.mem_toFinset _).mpr ⟨?_,?_⟩⟩
      · simp only [shift]
        rw [← sub_eq_add_neg, length_sub]
        have h₂' : lft ell T₂ < lft ell C + ell C.1 := h₂
        unfold lft at h₁ h₂'
        rw [abs_le]
        constructor <;> linarith [cap C.1]
      · simp only [shift]
        rw [← sub_eq_add_neg, map_sub]
        have n₁ := rowH k C rC
        have n₂ := rowH k _ ((rowShift _ _ _).mp r)
        simp only [shift, map_add] at n₂
        have n₃ := hw k
        have n₄ : ‖H T₂.2‖ ≤ (1+Bc) + 2*(1+Bc) := by
          have := norm_sub_le (H T₂.2 + H ((sigma.mat^k) *ᵥ w)) (H ((sigma.mat^k) *ᵥ w))
          rw [add_sub_cancel_right] at this
          linarith
        linarith [norm_sub_le (H C.2) (H T₂.2)]
    have Hneg : ∀ k, ‖H ((sigma.mat^k) *ᵥ (-v))‖ ≤ 2*(1+Bc) := fun k => by
      rw [Matrix.mulVec_neg, map_neg, norm_neg]; exact Hv k
    have slow : Slow sigma beta X := by
      rw [hX]
      unfold loop
      refine slow_comp lengths expands F largest (U := U) (M := M) (w₁ := 0) (w₂ := v) ?_ ?_ ?_ ?_
      · exact copy_comp cap (by rw [zobs]; linarith) (by rw [zobs]; linarith) (by linarith) high agree₀ agree₁
      · exact copy_comp cap (by linarith) high (by rw [zobs]; linarith) (by rw [zobs]; linarith)
          (fun C h₁ h₂ => (agree₀ C h₁ h₂).symm) (fun C h₁ h₂ => (agree₁ C h₁ h₂).symm)
      · intro k T₂ C r rC h₁ h₂
        refine fine (-v) Hneg k T₂ C ?_ rC h₁ h₂
        rw [Matrix.mulVec_zero, zero_sub] at r
        rw [Matrix.mulVec_neg]; exact r
      · intro k T₂ C r rC h₁ h₂
        refine fine v Hv k T₂ C ?_ rC h₁ h₂
        rw [Matrix.mulVec_zero, sub_zero] at r
        exact r
    have zero : ∑ a, φi a * moment ell X a = 0 := by
      have h := kill' (infl sigma i.1 X) (by rw [bd_infl, closed, map_zero]) (slow.inflate hb i.1)
      rw [moment_infl lengths i.1 closed φ'] at h
      exact (mul_eq_zero.mp h).resolve_left (pow_pos hb i.1).ne'
    rw [hX] at zero
    have area := loop_area lengths expands F cap roof0.le le v0.le gap low high A₀ A₁ φi (b := b)
      (by
        intro Q hQ
        rw [hφi]
        refine (small _).trans ?_
        rw [hb']
        refine mul_le_mul_of_nonneg_left ?_ Wt0
        obtain ⟨P,hP,p⟩ := hQ
        obtain ⟨y,hy⟩ := first_below lengths hb i.1 Q
        rw [zshift] at p
        exact rows₁ (M+i.1) (hM.trans (Nat.le_add_right _ _)) (y,(sigma.mat^i.1) *ᵥ Q.2)
          ⟨P,hP,by rw [zshift]; exact below_trans p hy⟩)
      zero
    rw [hφi] at area
    have card : (1:ℝ) ≤ S.card := by exact_mod_cast Finset.card_pos.mpr some
    have hnonneg : 0 ≤ a₁ - a₀ - roof := by linarith
    refine ⟨a₁ - a₀, (le_max_left q 0).trans (by linarith), ?_⟩
    have hmul : |probe i φ'| * (a₁ - a₀ - roof) * (1 : ℝ) ≤
        |probe i φ'| * (a₁ - a₀ - roof) * S.card :=
      mul_le_mul_of_nonneg_left card (mul_nonneg (abs_nonneg _) hnonneg)
    have hmul' : |probe i φ'| * (S.card * (a₁ - a₀ - roof)) ≤
        S.card * (2 * (b * (observedLength ell v + roof))) := by
      calc |probe i φ'| * (S.card * (a₁ - a₀ - roof))
          ≤ 2 * (b * (S.card * (observedLength ell v + roof))) := area
        _ = S.card * (2 * (b * (observedLength ell v + roof))) := by ring
    have hle' : (S.card : ℝ) * (|probe i φ'| * (a₁ - a₀ - roof)) ≤
        S.card * (2 * (b * (observedLength ell v + roof))) := by linarith
    exact le_of_mul_le_mul_left hle' (by positivity)
  have z := Foundations.Spectral.UnifiedCarrierGap.faithful_vanish_of_collar probe faithful φ' collar
  exact ⟨c₀,sub_eq_zero.mp z⟩

/-- Every closed chain is slow. -/
theorem every_closed_slow (hn : 2 ≤ n)
    (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec beta ell) (Z : Fin n → Lau n) (hZ : bd Z = 0) : Slow sigma beta Z := by
  obtain ⟨p,rfl⟩ : ∃ p, n = p+1 := ⟨n-1,by omega⟩
  have hb := zero_lt_one.trans pisot.2.1
  obtain ⟨_,_,_,_,_,_,_,_,_,faithful⟩ := contracted_data sigma 0 hn pisot irreducible lengths
  exact all_slow_of_annihilator lengths hb faithful (only_length hn pisot irreducible lengths) Z hZ

/-- Signed multiplicity of one tile. -/
noncomputable def co (A : Tile n) (X : Fin n → Lau n) : ℝ := ((X A.1).coeff A.2 : ℝ)

theorem co_add (A : Tile n) (X Y : Fin n → Lau n) : co A (X+Y) = co A X + co A Y := by
  unfold co
  rw [Pi.add_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  push_cast; ring

theorem co_sub (A : Tile n) (X Y : Fin n → Lau n) : co A (X-Y) = co A X - co A Y := by
  unfold co
  rw [Pi.sub_apply, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]
  push_cast; ring

theorem co_sum {ι : Type*} (A : Tile n) (s : Finset ι) (f : ι → Fin n → Lau n) : co A (∑ i ∈ s, f i) = ∑ i ∈ s, co A (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [co]
  | insert a s hs ih => rw [Finset.sum_insert hs, Finset.sum_insert hs, co_add, ih]

theorem co_tl (A Q : Tile n) : co A (tl Q) = open Classical in if Q = A then 1 else 0 := by
  classical
  unfold co tl
  by_cases h : A.1 = Q.1
  · rw [h, Pi.single_eq_same, mon, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases e : Q.2 = A.2
    · have : Q = A := Prod.ext h.symm e
      simp [this]
    · have : Q ≠ A := fun q => e (by rw [q])
      simp [e, this]
  · rw [Pi.single_eq_of_ne h]
    have : Q ≠ A := fun q => h (by rw [q])
    simp [this]

theorem co_chi (A : Tile n) (G : Finset (Tile n)) : co A (chi G) = open Classical in if A ∈ G then 1 else 0 := by
  classical
  unfold chi
  rw [co_sum]
  simp only [co_tl]
  rw [Finset.sum_ite_eq']

theorem card_le_nrm (X : Fin n → Lau n) (G : Finset (Tile n)) (h : ∀ A ∈ G, 1 ≤ co A X) : (G.card : ℝ) ≤ nrm X := by
  classical
  let s : Finset (Fin n → ℤ) := (Finset.univ.biUnion fun b => (X b).coeff.support) ∪ G.image Prod.snd
  have e : nrm X = ∑ A ∈ Finset.univ ×ˢ s, |co A X| := by
    unfold nrm
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [wt_eq _ _ s]
    · exact Finset.sum_congr rfl fun v _ => by simp [co]
    · exact (Finset.subset_biUnion_of_mem (fun b => (X b).coeff.support) (Finset.mem_univ b)).trans Finset.subset_union_left
  rw [e]
  have sub : G ⊆ Finset.univ ×ˢ s := fun A hA =>
    Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_union_right _ (Finset.mem_image_of_mem _ hA)⟩
  calc (G.card : ℝ) = ∑ A ∈ G, 1 := by simp
    _ ≤ ∑ A ∈ G, |co A X| := Finset.sum_le_sum fun A hA => (h A hA).trans (le_abs_self _)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => abs_nonneg _

set_option maxHeartbeats 4000000 in
/-- Two free tiles inside two words of equal count make the difference not slow. -/
theorem not_slow (lengths : sigma.LengthVec beta ell) (expands : 1 < beta) {lo hi : ℝ} {P Q : Tile n} (ne : P ≠ Q)
    (F : Family sigma beta ell (fun a b => a = b) lo hi (open Classical in {P,Q})) {u₁ u₂ : List (Fin n)} {D₀ : Fin n → ℤ}
    (i : Fin u₁.length) (j : Fin u₂.length) (hP : P = (u₁[i],D₀ + cut u₁ i)) (hQ : Q = (u₂[j],D₀ + cut u₂ j)) :
    ¬ Slow sigma beta (chain u₁ D₀ - chain u₂ D₀) := by
  classical
  intro slow
  have hb := zero_lt_one.trans expands
  let roof := ∑ a : Fin n, ell a
  have cap (a : Fin n) : ell a ≤ roof :=
    Finset.single_le_sum (fun b _ => (lengths.1 b).le) (Finset.mem_univ a)
  have roof0 : 0 < roof := (lengths.1 P.1).trans_le (cap _)
  have inP := F.inside P (Finset.mem_insert_self _ _)
  have inQ := F.inside Q (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have room := F.room
  obtain ⟨K,hK⟩ := slow ((hi-lo)/(2*roof)) (div_pos (by linarith) (by linarith))
  obtain ⟨K',hK'⟩ := pow_unbounded_of_one_lt (8*roof/(hi-lo)) expands
  let k := max K K'
  have wide : 8*roof < beta^k*(hi-lo) := by
    rw [div_lt_iff₀ (by linarith)] at hK'
    exact hK'.trans_le (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ expands.le (le_max_right _ _)) (by linarith))
  have pk := pow_pos hb k
  have bound := hK k (le_max_left _ _)
  have p₁ := mul_le_mul_of_nonneg_left inP.1 pk.le
  have p₂ := mul_le_mul_of_nonneg_left inP.2 pk.le
  have q₁ := mul_le_mul_of_nonneg_left inQ.1 pk.le
  have q₂ := mul_le_mul_of_nonneg_left inQ.2 pk.le
  obtain ⟨x,hx⟩ : ∃ x, x = beta^k*lo + roof := ⟨_,rfl⟩
  obtain ⟨y,hy⟩ : ∃ y, y = beta^k*hi - roof := ⟨_,rfl⟩
  have xy : x ≤ y := by rw [hx, hy]; nlinarith
  let G := (desc sigma k P).filter fun A => x < rgt ell A ∧ rgt ell A ≤ y
  have inG (A : Tile n) (hA : A ∈ G) : Below sigma k P A ∧ beta^k*lo < lft ell A ∧ lft ell A < beta^k*hi := by
    obtain ⟨a,b,c⟩ := Finset.mem_filter.mp hA
    have r : rgt ell A = lft ell A + ell A.1 := rfl
    exact ⟨(mem_desc _ _ _).mp a,by linarith [cap A.1],by linarith [lengths.1 A.1]⟩
  have coword (u : List (Fin n)) (A : Tile n) : co A (infl sigma k (chain u D₀)) =
      ∑ r : Fin u.length, if A ∈ desc sigma k (u[r],D₀ + cut u r) then 1 else 0 := by
    rw [chain_sum, infl_sum, co_sum]
    exact Finset.sum_congr rfl fun r _ => by rw [infl_tl lengths, co_chi]
  have many : (G.card : ℝ) ≤ nrm (infl sigma k (chain u₁ D₀ - chain u₂ D₀)) := by
    refine card_le_nrm _ G fun A hA => ?_
    obtain ⟨a,b,c⟩ := inG A hA
    rw [infl_sub, co_sub, coword, coword]
    have one : (1:ℝ) ≤ ∑ r : Fin u₁.length, if A ∈ desc sigma k (u₁[r],D₀ + cut u₁ r) then (1:ℝ) else 0 := by
      have h : (if A ∈ desc sigma k (u₁[i],D₀ + cut u₁ i) then (1:ℝ) else 0) = 1 := by
        rw [if_pos]
        rw [mem_desc, ← hP]; exact a
      refine h.symm.le.trans ?_
      exact Finset.single_le_sum (f := fun r : Fin u₁.length => if A ∈ desc sigma k (u₁[r],D₀ + cut u₁ r) then (1:ℝ) else 0)
        (fun r _ => by split_ifs <;> norm_num) (Finset.mem_univ i)
    have none : ∑ r : Fin u₂.length, (if A ∈ desc sigma k (u₂[r],D₀ + cut u₂ r) then (1:ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [if_neg]
      intro h
      rw [mem_desc] at h
      obtain ⟨i₁,i₂⟩ := below_inside lengths h
      have lr := lft_lt_rgt lengths A
      have e : r = j := by
        have ll (r : Fin u₂.length) : lft ell (u₂[r],D₀ + cut u₂ r) = observedLength ell D₀ + pos ell u₂ r := by
          simp only [lft, length_add, pos_cut]
        have rr (r : Fin u₂.length) : rgt ell (u₂[r],D₀ + cut u₂ r) = observedLength ell D₀ + pos ell u₂ (r+1) := by
          have := ll r
          rw [pos_succ ell u₂ r r.2]
          unfold rgt lft at *
          simp only [Fin.getElem_fin] at *
          linarith
        rw [hQ] at q₁ q₂
        rw [ll] at i₁ q₁
        rw [rr] at i₂ q₂
        have g₁ : observedLength ell D₀ + pos ell u₂ r < observedLength ell D₀ + pos ell u₂ (j+1) :=
          lt_of_mul_lt_mul_left (by linarith) pk.le
        have g₂ : observedLength ell D₀ + pos ell u₂ j < observedLength ell D₀ + pos ell u₂ (r+1) :=
          lt_of_mul_lt_mul_left (by linarith) pk.le
        rcases lt_trichotomy r.1 j.1 with lt | eq | lt
        · have := pos_mono ell lengths.1 u₂ (Nat.succ_le_of_lt lt)
          rw [Nat.succ_eq_add_one] at this
          linarith
        · exact Fin.ext eq
        · have := pos_mono ell lengths.1 u₂ (Nat.succ_le_of_lt lt)
          rw [Nat.succ_eq_add_one] at this
          linarith
      subst e
      rw [← hQ] at h
      exact F.free P (Finset.mem_insert_self _ _) Q (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) ne k A A
        a h b c rfl rfl
    rw [none]
    linarith
  -- total length of the listed tiles
  obtain ⟨X,hX,x₁,x₂⟩ := below_exists (m := k) (t := x) lengths (P := P) (by linarith) (by linarith)
  obtain ⟨Y,hY,y₁,y₂⟩ := below_exists (m := k) (t := y) lengths (P := P) (by linarith) (by linarith)
  have tel := row_tel lengths (observedLength ell) xy hX x₁ x₂ hY y₁ y₂
  simp only [length_add, length_single, add_sub_cancel_left] at tel
  have len₁ : ∑ A ∈ G, ell A.1 ≤ G.card * roof := by
    rw [← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun A _ => cap A.1
  have rY : rgt ell Y = observedLength ell Y.2 + ell Y.1 := rfl
  have lX : lft ell X = observedLength ell X.2 := rfl
  have tel' : ∑ A ∈ G, ell A.1 = observedLength ell Y.2 - observedLength ell X.2 := tel
  have c₁ : beta^k*(hi-lo) - 3*roof ≤ G.card * roof := by
    have := cap Y.1
    rw [tel'] at len₁
    nlinarith
  have c₂ : (G.card : ℝ) ≤ (hi-lo)/(2*roof)*beta^k := many.trans bound
  have c₃ : (G.card : ℝ) * roof ≤ (hi-lo)/2*beta^k := by
    have := mul_le_mul_of_nonneg_right c₂ roof0.le
    calc _ ≤ _ := this
      _ = _ := by field_simp
  nlinarith

/-- There is no real trap: no finite closed set of noncoincident overlaps contains
an overlap realised by a return in the source. All alphabets of size at least two,
units and nonunits. -/
theorem no_real_trap (hn : 2 ≤ n)
    (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec beta ell)
    {T : Finset (Overlap n)} (trap : sigma.IsTrapSet beta ell T)
    (o : Overlap n) (ho : o ∈ T) (real : sigma.RealOverlap beta ell o) : False := by
  classical
  have expands := pisot.2.1
  have hb := zero_lt_one.trans expands
  obtain ⟨d,root,i,j,r,s,P,Q,lo,hi,_,hP,hQ,ne,F⟩ := return_family (R := fun a b : Fin n => a = b) lengths hb
    (fun _ => rfl) (fun _ _ h => h.symm) trap (fun a ha z l => trap.noncoin a ha ⟨l,z⟩) o ho real
  obtain ⟨W,hW⟩ : ∃ W, sigma.iter d root = W := ⟨_,rfl⟩
  revert i j r s
  rw [hW]
  intro i j r s _ hP hQ
  simp only [List.get_eq_getElem] at hP hQ
  have word (a b : ℕ) (h : a ≤ b) : cut W b - cut W a = ab ((W.take b).drop a) := by
    have e : W.take b = W.take a ++ (W.take b).drop a := by
      conv_lhs => rw [← List.take_append_drop a (W.take b)]
      rw [List.take_take, min_eq_left h]
    unfold cut
    conv_lhs => rw [e]
    rw [ab_append]; abel
  rcases le_total r.1 s.1 with rs | rs
  · obtain ⟨y,hy⟩ : ∃ y, y = (W.take s).drop r := ⟨_,rfl⟩
    have δ : cut W s - cut W r = ab y := by rw [hy]; exact word _ _ rs
    have closed : bd (chain (W++y) 0 - chain (y++W) 0) = 0 := by
      rw [bd_sub, bd_chain, bd_chain, ab_append, ab_append, add_comm (ab y)]; simp
    refine not_slow lengths expands ne F (u₁ := W++y) (u₂ := y++W) (D₀ := 0)
      ⟨i.1,by rw [List.length_append]; have := i.2; omega⟩ ⟨y.length+j.1,by rw [List.length_append]; have := j.2; omega⟩ ?_ ?_
      (every_closed_slow hn pisot irreducible lengths _ closed)
    · rw [hP]
      refine Prod.ext ?_ ?_
      · simp
      · simp only [zero_add, cut]
        rw [List.take_append_of_le_length i.2.le]
    · rw [hQ, δ]
      refine Prod.ext ?_ ?_
      · simp
      · simp only [zero_add, cut]
        rw [List.take_append, List.take_of_length_le (l := y) (i := y.length+j.1) (by omega), show y.length+j.1-y.length = j.1 by omega, ab_append, add_comm]
  · obtain ⟨y,hy⟩ : ∃ y, y = (W.take r).drop s := ⟨_,rfl⟩
    have δ : cut W s - cut W r = -ab y := by rw [hy, ← word _ _ rs]; abel
    have closed : bd (chain (y++W) (-ab y) - chain (W++y) (-ab y)) = 0 := by
      rw [bd_sub, bd_chain, bd_chain, ab_append, ab_append, add_comm (ab y)]; simp
    refine not_slow lengths expands ne F (u₁ := y++W) (u₂ := W++y) (D₀ := -ab y)
      ⟨y.length+i.1,by rw [List.length_append]; have := i.2; omega⟩ ⟨j.1,by rw [List.length_append]; have := j.2; omega⟩ ?_ ?_
      (every_closed_slow hn pisot irreducible lengths _ closed)
    · rw [hP]
      refine Prod.ext ?_ ?_
      · simp
      · simp only [cut]
        rw [List.take_append, List.take_of_length_le (l := y) (i := y.length+i.1) (by omega), show y.length+i.1-y.length = i.1 by omega, ab_append]
        abel
    · rw [hQ, δ]
      refine Prod.ext ?_ ?_
      · simp
      · simp only [cut]
        rw [List.take_append_of_le_length j.2.le, add_comm]

/-- The statement of the Pisot conjecture in trap form, for every alphabet. -/
theorem pisot_conjecture : PisotConjectureTrap := by
  classical
  rintro n σ ⟨det,_⟩ ⟨β,ℓ,pisot,lengths,T,⟨o,ho,real⟩,noncoin,closed⟩
  have trap : σ.IsTrapSet β ℓ T := ⟨fun o ho => (noncoin o ho).1,fun o ho => (noncoin o ho).2,closed⟩
  by_cases hn : 2 ≤ n
  · have irr : Irreducible ((σ.mat.map (Int.castRingHom ℚ)).charpoly) := by
      have h0 : σ.mat.charpoly.coeff 0 ≠ 0 := by
        intro z
        apply det
        rw [Matrix.det_eq_sign_charpoly_coeff, z, mul_zero]
      have h := irreducible_of_pisot pisot h0
      rw [Matrix.charpoly_map]
      exact (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast pisot.1.isPrimitive).mp h
    exact no_real_trap hn pisot irr lengths trap o ho real
  · -- with at most one letter every offset of a real overlap is zero
    obtain ⟨k,a,i,j,r,s,hi,hj,hr,hs,_,_,_,off,ov⟩ := real
    have n1 : n = 1 := by have := a.2; omega
    subst n1
    have one (x : Fin 1) : x = 0 := Subsingleton.elim _ _
    have len (w : List (Fin 1)) (q : ℕ) (hq : q ≤ w.length) : pos ℓ w q = q * ℓ 0 := by
      induction q with
      | zero => simp [pos]
      | succ q ih =>
        rw [pos_succ ℓ w q (by omega), ih (by omega), one w[q]]
        push_cast; ring
    rw [len _ _ hj.le, len _ _ hr.le, len _ _ hs.le, len _ _ hi.le] at off
    have l0 := lengths.1 0
    obtain ⟨o₁,o₂⟩ := ov
    rw [one o.1, off] at o₁
    rw [one o.2.1, off] at o₂
    have e : ((j:ℝ) * ℓ 0 - (r * ℓ 0 - s * ℓ 0) - i * ℓ 0) = (((j:ℤ) - (r - s) - i : ℤ) : ℝ) * ℓ 0 := by push_cast; ring
    rw [e] at o₁ o₂ off
    have u₁ : (((j:ℤ) - (r - s) - i : ℤ) : ℝ) < 1 := by
      by_contra! ge
      have := mul_le_mul_of_nonneg_right ge l0.le
      linarith
    have u₂ : (-1:ℝ) < (((j:ℤ) - (r - s) - i : ℤ) : ℝ) := by
      by_contra! le
      have := mul_le_mul_of_nonneg_right le l0.le
      linarith
    have z : ((j:ℤ) - (r - s) - i : ℤ) = 0 := by
      have a₁ : ((j:ℤ) - (r - s) - i : ℤ) < 1 := by exact_mod_cast u₁
      have a₂ : (-1:ℤ) < ((j:ℤ) - (r - s) - i : ℤ) := by exact_mod_cast u₂
      omega
    refine (noncoin o ho).2 ⟨by rw [one o.1, one o.2.1],?_⟩
    rw [off, z]; simp

end PisotSpec.NoRealTrap
