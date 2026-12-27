import Foundations.Substitutions.Dynamics.RecurrentLoops

/-! Arbitrarily long loops with one fixed nonzero translation. -/

namespace PisotSpec.LongLoops

open Matrix Subst NonunitReturnSeparation OrderedSourceRefinement StaggeredReturnFamily
open OrderedResidueSupport OrderedShiftTurns ExposedPairExclusion DigitOccupancy SignedBlockBudget
open NormGapPacking LevelBalance RareJointZero ResetBranching ForkPersistence ForkItinerary TileChains SlowSpan
open UnmatchedDecay RecurrentLoops

variable {n : ℕ} {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}

theorem row_bound (S : Finset (Tile n)) {I : Type} [Fintype I] (H : (Fin n → ℤ) →+ (I → ℂ)) (Bc : ℝ)
    (cutB : ∀ m r i, ‖H (cut (sigma.iter m r) i)‖ ≤ Bc)
    (decay : ∀ N : Fin n → ℤ, ∃ M, ∀ m, M ≤ m → ‖H ((sigma.mat^m) *ᵥ N)‖ ≤ 1) :
    ∃ M₀, ∀ m, M₀ ≤ m → ∀ Q, Row sigma m S 0 Q → ‖H Q.2‖ ≤ 1+Bc := by
  classical
  choose Md hMd using decay
  refine ⟨S.sup fun P => Md P.2,fun m hm Q hQ => ?_⟩
  obtain ⟨P,hP,i,hi,h⟩ := hQ
  have e : Q = ((sigma.iter m P.1)[i], (sigma.mat^m) *ᵥ P.2 + cut (sigma.iter m P.1) i) := by
    rw [← h]; simp [shift]
  rw [e]
  simp only [map_add]
  exact (norm_add_le _ _).trans (add_le_add
    (hMd P.2 m ((Finset.le_sup (f := fun P => Md P.2) hP).trans hm)) (cutB _ _ _))

/-- The first descendant starts at the inflated start. -/
theorem first_below (lengths : sigma.LengthVec beta ell) (hb : 0 < beta) (j : ℕ) (Q : Tile n) :
    ∃ y, Below sigma j Q (y,(sigma.mat^j) *ᵥ Q.2) := by
  obtain ⟨y,r,hy⟩ : ∃ y r, sigma.iter j Q.1 = y::r := by
    cases h : sigma.iter j Q.1 with
    | nil =>
      have e := sigma.len_iter lengths j Q.1
      rw [h] at e
      simp only [len, List.map_nil, List.sum_nil] at e
      exact absurd e.symm (mul_pos (pow_pos hb j) (lengths.1 Q.1)).ne'
    | cons y r => exact ⟨y,r,rfl⟩
  refine ⟨y,0,by simp [hy],?_⟩
  simp only [cut]
  congr 1
  · simp [hy]
  · simp [ab_nil]

set_option maxHeartbeats 2000000 in
theorem loops_exist_word (lengths : sigma.LengthVec beta ell) (expands : 1 < beta)
    {I : Type} [Fintype I] (H : (Fin n → ℤ) →+ (I → ℂ)) (Bc : ℝ)
    (cutB : ∀ m r i, ‖H (cut (sigma.iter m r) i)‖ ≤ Bc)
    (decay : ∀ N : Fin n → ℤ, ∃ M, ∀ m, M ≤ m → ‖H ((sigma.mat^m) *ᵥ N)‖ ≤ 1)
    (fin : ∀ r s : ℝ, {D : Fin n → ℤ | |observedLength ell D| ≤ r ∧ ‖H D‖ ≤ s}.Finite)
    {lo hi : ℝ} {S : Finset (Tile n)} (F : Family sigma beta ell (fun a b => a = b) lo hi S) (some : S.Nonempty)
    {roof : ℝ} (cap : ∀ a, ell a ≤ roof) (roof0 : 0 < roof) (Mmin : ℕ) :
    ∃ v : Fin n → ℤ, 0 < observedLength ell v ∧
      (∃ (m : ℕ) (x : Fin n) (i j : ℕ), i ≤ j ∧ v = cut (sigma.iter m x) j - cut (sigma.iter m x) i) ∧ (∀ j, ‖H ((sigma.mat^j) *ᵥ v)‖ ≤ 2*(1+Bc)) ∧
      ∀ R : ℝ, ∃ (M : ℕ) (a₀ a₁ : ℝ), Mmin ≤ M ∧ (∀ j Q, Row sigma (M+j) S 0 Q → ‖H Q.2‖ ≤ 1+Bc) ∧ R ≤ a₁ - a₀ ∧
        beta^M*lo + roof < a₀ ∧ a₁ + observedLength ell v < beta^M*hi ∧
        Agree sigma ell S M v a₀ ∧ Agree sigma ell S M v a₁ := by
  classical
  have hb := zero_lt_one.trans expands
  have lpos := lengths.1
  obtain ⟨P,hP⟩ := some
  obtain ⟨M₀',rows'⟩ := row_bound S H Bc cutB decay
  let M₀ := max M₀' Mmin
  have rows : ∀ m, M₀ ≤ m → ∀ Q, Row sigma m S 0 Q → ‖H Q.2‖ ≤ 1+Bc := fun m hm => rows' m ((le_max_left _ _).trans hm)
  obtain ⟨a₁',_,least⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin n)) ell ⟨P.1,Finset.mem_univ _⟩
  have μ0 := lpos a₁'
  let U : Finset (Tile n) := Finset.univ ×ˢ (fin roof (2*(1+Bc))).toFinset
  let N₀ := U.powerset.card
  let V : Finset (Fin n → ℤ) := (fin ((N₀+1)*roof) (2*(1+Bc))).toFinset
  -- a statement for one gap length
  let Stat (G : ℕ) (v : Fin n → ℤ) : Prop := 0 < observedLength ell v ∧
    (∃ (m : ℕ) (x : Fin n) (i j : ℕ), i ≤ j ∧ v = cut (sigma.iter m x) j - cut (sigma.iter m x) i) ∧ (∀ j, ‖H ((sigma.mat^j) *ᵥ v)‖ ≤ 2*(1+Bc)) ∧
    ∃ (M : ℕ) (a₀ a₁ : ℝ), Mmin ≤ M ∧ (∀ j Q, Row sigma (M+j) S 0 Q → ‖H Q.2‖ ≤ 1+Bc) ∧ (G:ℝ) * ell a₁' ≤ a₁ - a₀ ∧
      beta^M*lo + roof < a₀ ∧ a₁ + observedLength ell v < beta^M*hi ∧
      Agree sigma ell S M v a₀ ∧ Agree sigma ell S M v a₁
  have main (G : ℕ) : ∃ v ∈ V, Stat G v := by
    let B' := N₀+1+G
    let T := (V.card+1)*B'
    obtain ⟨M₁,hM₁⟩ := pow_unbounded_of_one_lt ((2+(T+1))*roof/(hi-lo)) expands
    have room := F.room
    rw [div_lt_iff₀ (by linarith)] at hM₁
    let M := max M₀ M₁
    have wide : (2+(T+1))*roof < beta^M*(hi-lo) :=
      hM₁.trans_le (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ expands.le (le_max_right _ _)) (by linarith))
    have pM := pow_pos hb M
    obtain ⟨in₁,in₂⟩ := F.inside P hP
    have in₁' := mul_le_mul_of_nonneg_left in₁ pM.le
    have in₂' := mul_le_mul_of_nonneg_left in₂ pM.le
    obtain ⟨W,hW⟩ : ∃ W, sigma.iter M P.1 = W := ⟨_,rfl⟩
    let c : ℕ → Fin n → ℤ := fun i => (sigma.mat^M) *ᵥ P.2 + cut W i
    let τ : ℕ → ℝ := fun i => observedLength ell (c i)
    have τe (i : ℕ) : τ i = beta^M*lft ell P + pos ell W i := by
      simp only [τ, c, length_add, length_pow lengths, pos_cut, lft]
    have up (i : ℕ) : τ (i+1) ≤ τ i + roof := by
      rw [τe, τe]
      by_cases h : i < W.length
      · rw [pos_succ ell W i h]; linarith [cap W[i]]
      · have : W.take (i+1) = W.take i := by
          rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
        unfold pos
        rw [this]; linarith
    have ups (i s : ℕ) : τ (i+s) ≤ τ i + s*roof := by
      induction s with
      | zero => simp
      | succ s ih =>
        have := up (i+s)
        push_cast
        rw [← add_assoc]
        linarith
    have dn (i : ℕ) (h : i < W.length) : τ i + ell a₁' ≤ τ (i+1) := by
      rw [τe, τe, pos_succ ell W i h]
      linarith [least W[i] (Finset.mem_univ _)]
    have dns (i s : ℕ) (h : i+s ≤ W.length) : τ i + s*ell a₁' ≤ τ (i+s) := by
      induction s with
      | zero => simp
      | succ s ih =>
        have := ih (by omega)
        have := dn (i+s) (by omega)
        push_cast
        rw [← add_assoc]
        linarith
    obtain ⟨X,⟨i₀,hi₀,rfl⟩,x₁,x₂⟩ := below_exists (m := M) (t := beta^M*lo + 2*roof) lengths (P := P)
      (by linarith) (by linear_combination in₂' + wide + ((T:ℝ) + 1) * roof0)
    simp only [hW] at hi₀ x₁ x₂
    have x₁' : τ i₀ ≤ beta^M*lo + 2*roof := x₁
    have x₂' : beta^M*lo + roof < τ i₀ := by
      have : beta^M*lo + 2*roof < τ i₀ + ell W[i₀] := x₂
      linarith [cap W[i₀]]
    have whole : τ W.length = beta^M * rgt ell P := by
      rw [τe, pos_length, ← hW]
      have this : (List.map ell (sigma.iter M P.1)).sum = beta^M * ell P.1 := sigma.len_iter lengths M P.1
      unfold rgt lft
      linarith
    have index (s : ℕ) (hs : s ≤ T) : i₀ + s < W.length := by
      by_contra! ge
      have h := ups i₀ (W.length - i₀)
      rw [show i₀ + (W.length-i₀) = W.length by omega, whole] at h
      have : ((W.length - i₀ : ℕ) : ℝ) ≤ T := by exact_mod_cast (by omega)
      have := mul_le_mul_of_nonneg_right this roof0.le
      exact lt_irrefl (0:ℝ) (by linear_combination h + this + x₁' + in₂' + wide + roof0)
    have lowτ (s : ℕ) (hs : s ≤ T) : beta^M*lo + roof < τ (i₀+s) := by
      have := dns i₀ s (index s hs).le
      have : 0 ≤ (s:ℝ)*ell a₁' := mul_nonneg (Nat.cast_nonneg _) μ0.le
      linarith
    have highτ (s : ℕ) (hs : s ≤ T) : τ (i₀+s) < beta^M*hi := by
      have u1 := ups i₀ s
      have h : (s:ℝ) ≤ T := by exact_mod_cast hs
      have u2 := mul_le_mul_of_nonneg_right h roof0.le
      linear_combination u1 + u2 + x₁' + wide + roof0
    have rowc (s : ℕ) (hs : s ≤ T) : Row sigma M S 0 (W[i₀+s]'(index s hs),c (i₀+s)) := by
      refine ⟨P,hP,i₀+s,by rw [hW]; exact index s hs,?_⟩
      simp [shift, hW, c]
    have Hc (j s : ℕ) (hs : s ≤ T) : ‖H ((sigma.mat^j) *ᵥ c (i₀+s))‖ ≤ 1+Bc := by
      obtain ⟨Q,hQ,q⟩ := rowc s hs
      obtain ⟨y,hy⟩ := first_below lengths hb j (W[i₀+s]'(index s hs),c (i₀+s))
      refine rows (M+j) ((le_max_left _ _).trans (Nat.le_add_right _ _)) (y,(sigma.mat^j) *ᵥ c (i₀+s)) ⟨Q,hQ,?_⟩
      have z : ∀ A : Tile n, shift 0 A = A := fun A => by simp [shift]
      rw [z] at q ⊢
      exact below_trans q hy
    -- relative states
    let state : ℕ → Finset (Tile n) := fun s => (cfg sigma ell S M (τ (i₀+s))).image (shift (-c (i₀+s)))
    have stateU (s : ℕ) (hs : s ≤ T) : state s ∈ U.powerset := by
      rw [Finset.mem_powerset]
      intro A hA
      obtain ⟨C,hC,rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨Q,hQ,q₁,q₂,q₃⟩ := (mem_cfg lengths hb F (by linarith [lowτ s hs]) (highτ s hs) C).mp hC
      refine Finset.mem_product.mpr ⟨Finset.mem_univ _,(Set.Finite.mem_toFinset _).mpr ⟨?_,?_⟩⟩
      · simp only [shift]
        rw [← sub_eq_add_neg, length_sub]
        have q₂' : observedLength ell C.2 ≤ observedLength ell (c (i₀+s)) := q₂
        have q₃' : observedLength ell (c (i₀+s)) < observedLength ell C.2 + ell C.1 := q₃
        rw [abs_le]
        constructor <;> linarith [cap C.1]
      · simp only [shift]
        rw [← sub_eq_add_neg, map_sub]
        have n₁ : ‖H C.2‖ ≤ 1+Bc := rows M (le_max_left _ _) C ⟨Q,hQ,by simpa [shift] using q₁⟩
        have n₂ := Hc 0 s hs
        simp only [pow_zero, Matrix.one_mulVec] at n₂
        linarith [norm_sub_le (H C.2) (H (c (i₀+s)))]
    -- one repeat inside each block
    have block (q : ℕ) (hq : q ≤ V.card) : ∃ r r', r < r' ∧ r' ≤ N₀ ∧ state (q*B'+r) = state (q*B'+r') := by
      have inT (r : ℕ) (hr : r ≤ N₀) : q*B'+r ≤ T := by
        have : q*B' ≤ V.card*B' := Nat.mul_le_mul_right _ hq
        have e : T = V.card*B' + B' := by simp only [T]; ring
        have : N₀ ≤ B' := by simp only [B']; omega
        omega
      have card : U.powerset.card < (Finset.range (N₀+1)).card := by rw [Finset.card_range]; exact Nat.lt_succ_self _
      obtain ⟨r,hr,r',hr',ne,e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to card
        (f := fun r => state (q*B'+r)) (fun r hr => stateU _ (inT r (by rw [Finset.mem_coe, Finset.mem_range] at hr; omega)))
      rw [Finset.mem_range] at hr hr'
      rcases lt_or_gt_of_ne ne with h | h
      · exact ⟨r,r',h,by omega,e⟩
      · exact ⟨r',r,h,by omega,e.symm⟩
    choose! r r' hr hr' er using block
    let vq : ℕ → Fin n → ℤ := fun q => c (i₀+(q*B'+r' q)) - c (i₀+(q*B'+r q))
    have inT (q : ℕ) (hq : q ≤ V.card) (s : ℕ) (hs : s ≤ N₀) : q*B'+s ≤ T := by
      have : q*B' ≤ V.card*B' := Nat.mul_le_mul_right _ hq
      have e : T = V.card*B' + B' := by simp only [T]; ring
      have : N₀ ≤ B' := by simp only [B']; omega
      omega
    have lenv (q : ℕ) (hq : q ≤ V.card) : observedLength ell (vq q) = τ (i₀+(q*B'+r' q)) - τ (i₀+(q*B'+r q)) := by
      simp only [vq]; rw [length_sub]
    have posv (q : ℕ) (hq : q ≤ V.card) : 0 < observedLength ell (vq q) := by
      rw [lenv q hq]
      have h := dns (i₀+(q*B'+r q)) (r' q - r q) (by
        have := index (q*B'+r' q) (inT q hq _ (hr' q hq))
        have := hr q hq
        omega)
      rw [show i₀+(q*B'+r q) + (r' q - r q) = i₀+(q*B'+r' q) by have := hr q hq; omega] at h
      have : (0:ℝ) < ((r' q - r q : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt (hr q hq)
      linear_combination h + mul_pos this μ0
    have Hv (q : ℕ) (hq : q ≤ V.card) (j : ℕ) : ‖H ((sigma.mat^j) *ᵥ vq q)‖ ≤ 2*(1+Bc) := by
      simp only [vq]
      rw [Matrix.mulVec_sub, map_sub]
      have a := Hc j _ (inT q hq _ (hr' q hq))
      have b := Hc j _ (inT q hq (r q) ((hr q hq).le.trans (hr' q hq)))
      linarith [norm_sub_le (H ((sigma.mat^j) *ᵥ c (i₀+(q*B'+r' q)))) (H ((sigma.mat^j) *ᵥ c (i₀+(q*B'+r q))))]
    have inV (q : ℕ) (hq : q ≤ V.card) : vq q ∈ V := by
      refine (Set.Finite.mem_toFinset _).mpr ⟨?_,?_⟩
      · rw [abs_of_pos (posv q hq), lenv q hq]
        have h := ups (i₀+(q*B'+r q)) (r' q - r q)
        rw [show i₀+(q*B'+r q) + (r' q - r q) = i₀+(q*B'+r' q) by have := hr q hq; omega] at h
        have : ((r' q - r q : ℕ) : ℝ) ≤ N₀+1 := by
          have := hr' q hq
          exact_mod_cast (by omega : r' q - r q ≤ N₀+1)
        have := mul_le_mul_of_nonneg_right this roof0.le
        linarith
      · have := Hv q hq 0
        simpa using this
    have agree (q : ℕ) (hq : q ≤ V.card) : Agree sigma ell S M (vq q) (τ (i₀+(q*B'+r q))) := by
      unfold Agree
      have t : τ (i₀+(q*B'+r q)) + observedLength ell (vq q) = τ (i₀+(q*B'+r' q)) := by rw [lenv q hq]; ring
      rw [t]
      have e := congrArg (Finset.image (shift (c (i₀+(q*B'+r' q))))) (er q hq)
      simp only [state] at e
      rw [Finset.image_image, Finset.image_image] at e
      have id' : (shift (c (i₀+(q*B'+r' q))) ∘ shift (-c (i₀+(q*B'+r' q))) : Tile n → Tile n) = id := by
        funext Q; exact shift_back _ Q
      have id : (shift (c (i₀+(q*B'+r' q))) ∘ shift (-c (i₀+(q*B'+r q))) : Tile n → Tile n) = shift (vq q) := by
        funext Q
        simp only [Function.comp, shift, vq]
        congr 1
        abel
      rw [id', id, Finset.image_id] at e
      exact e.symm
    -- two blocks with one translation
    have card : V.card < (Finset.range (V.card+1)).card := by rw [Finset.card_range]; exact Nat.lt_succ_self _
    obtain ⟨q,hq,q',hq',ne,e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to card (f := vq)
      (fun q hq => inV q (by rw [Finset.mem_coe, Finset.mem_range] at hq; omega))
    rw [Finset.mem_range] at hq hq'
    wlog lt : q < q' generalizing q q'
    · exact this q' hq' q hq ne.symm e.symm (by omega)
    have hq₁ : q ≤ V.card := by omega
    have hq₂ : q' ≤ V.card := by omega
    refine ⟨vq q,inV q hq₁,posv q hq₁,⟨M,P.1,i₀+(q*B'+r q),i₀+(q*B'+r' q),by have := hr q hq₁; omega,
      by rw [hW]; simp only [vq, c]; abel⟩,Hv q hq₁,M,τ (i₀+(q*B'+r q)),τ (i₀+(q'*B'+r q')),
      (le_max_right _ _).trans (le_max_left _ _),?_,?_,?_,?_,agree q hq₁,?_⟩
    · exact fun j Q hQ => rows (M+j) ((le_max_left _ _).trans (Nat.le_add_right _ _)) Q hQ
    · have far : q*B'+r q + G ≤ q'*B'+r q' := by
        have : (q+1)*B' ≤ q'*B' := Nat.mul_le_mul_right _ lt
        have := hr q hq₁
        have := hr' q hq₁
        have e : (q+1)*B' = q*B' + B' := by ring
        have : B' = N₀+1+G := rfl
        omega
      have h := dns (i₀+(q*B'+r q)) (q'*B'+r q' - (q*B'+r q)) (by
        have := index (q'*B'+r q') (inT q' hq₂ _ ((hr q' hq₂).le.trans (hr' q' hq₂)))
        omega)
      rw [show i₀+(q*B'+r q) + (q'*B'+r q' - (q*B'+r q)) = i₀+(q'*B'+r q') by omega] at h
      have : (G:ℝ) ≤ ((q'*B'+r q' - (q*B'+r q) : ℕ) : ℝ) := by exact_mod_cast (by omega)
      have := mul_le_mul_of_nonneg_right this μ0.le
      linarith
    · exact lowτ _ (inT q hq₁ _ ((hr q hq₁).le.trans (hr' q hq₁)))
    · rw [e, lenv q' hq₂]
      have := highτ _ (inT q' hq₂ _ (hr' q' hq₂))
      linarith
    · rw [e]; exact agree q' hq₂
  -- one translation for all gap lengths
  choose f fV fS using main
  obtain ⟨v,hv⟩ := Finite.exists_infinite_fiber (fun G : ℕ => (⟨f G,fV G⟩ : V))
  have inf := Set.infinite_coe_iff.mp hv
  obtain ⟨G₁,hG₁⟩ := inf.nonempty
  have ev (G : ℕ) (hG : G ∈ (fun G : ℕ => (⟨f G,fV G⟩ : V)) ⁻¹' {v}) : f G = v.1 := by
    have : (⟨f G,fV G⟩ : V) = v := hG
    exact congrArg Subtype.val this
  have s₁ := fS G₁
  rw [ev G₁ hG₁] at s₁
  refine ⟨v.1,s₁.1,s₁.2.1,s₁.2.2.1,fun R => ?_⟩
  obtain ⟨g,hg⟩ := exists_nat_gt (R/ell a₁')
  rw [div_lt_iff₀ μ0] at hg
  obtain ⟨G,hG,lt⟩ := inf.exists_gt g
  have s := fS G
  rw [ev G hG] at s
  obtain ⟨_,_,_,M,a₀,a₁,x₀,x₁,x₂,x₃⟩ := s
  refine ⟨M,a₀,a₁,x₀,x₁,?_,x₃⟩
  have : (g:ℝ) ≤ G := by exact_mod_cast lt.le
  have := mul_le_mul_of_nonneg_right this μ0.le
  linarith

/-- The recurrent loops, without the word of the translation. -/
theorem loops_exist (lengths : sigma.LengthVec beta ell) (expands : 1 < beta)
    {I : Type} [Fintype I] (H : (Fin n → ℤ) →+ (I → ℂ)) (Bc : ℝ)
    (cutB : ∀ m r i, ‖H (cut (sigma.iter m r) i)‖ ≤ Bc)
    (decay : ∀ N : Fin n → ℤ, ∃ M, ∀ m, M ≤ m → ‖H ((sigma.mat^m) *ᵥ N)‖ ≤ 1)
    (fin : ∀ r s : ℝ, {D : Fin n → ℤ | |observedLength ell D| ≤ r ∧ ‖H D‖ ≤ s}.Finite)
    {lo hi : ℝ} {S : Finset (Tile n)} (F : Family sigma beta ell (fun a b => a = b) lo hi S) (some : S.Nonempty)
    {roof : ℝ} (cap : ∀ a, ell a ≤ roof) (roof0 : 0 < roof) (Mmin : ℕ) :
    ∃ v : Fin n → ℤ, 0 < observedLength ell v ∧ (∀ j, ‖H ((sigma.mat^j) *ᵥ v)‖ ≤ 2*(1+Bc)) ∧
      ∀ R : ℝ, ∃ (M : ℕ) (a₀ a₁ : ℝ), Mmin ≤ M ∧ (∀ j Q, Row sigma (M+j) S 0 Q → ‖H Q.2‖ ≤ 1+Bc) ∧ R ≤ a₁ - a₀ ∧
        beta^M*lo + roof < a₀ ∧ a₁ + observedLength ell v < beta^M*hi ∧
        Agree sigma ell S M v a₀ ∧ Agree sigma ell S M v a₁ := by
  classical
  obtain ⟨v, v0, -, Hv, loops⟩ := loops_exist_word lengths expands H Bc cutB decay fin F some cap roof0 Mmin
  exact ⟨v, v0, Hv, loops⟩

end PisotSpec.LongLoops
