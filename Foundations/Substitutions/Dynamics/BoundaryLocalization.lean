import Foundations.Substitutions.Dynamics.RareJointZero

/-! Localizing the slow zero at supertile boundaries of one placed row.

Boundaries of opposite arms are a fixed fraction of a supertile apart unless
they are a common cut. Hence every interval between boundary events is longer
than any fixed return time, and the zero of the slow count can be moved to the
start of its interval without changing the ancestor pair. -/

namespace PisotSpec.BoundaryLocalization

open Matrix Subst NonunitReturnSeparation OrderedSourceRefinement StaggeredReturnFamily
open OrderedResidueSupport OrderedShiftTurns ExposedPairExclusion DigitOccupancy SignedBlockBudget
open NormGapPacking LevelBalance RareJointZero

variable {n : ℕ}

/-- No cut of the first range equals a placed cut of the second range. -/
def Apart (sigma : Subst n) (d : ℕ) (root : Fin n) (N : Fin n → ℤ) (m i₀ j₀ Λ : ℕ) : Prop :=
  ∀ s s', s ≤ Λ → s' ≤ Λ → cut (sigma.iter (d+m) root) (i₀+s) ≠
    cut (sigma.iter (d+m) root) (j₀+s') + (sigma.mat^m) *ᵥ N

set_option maxHeartbeats 2000000 in
/-- Matched index ranges of any length inside the actual placed return row. The
ranges are synchronized by the exact anchor and no two of their cuts agree. -/
theorem placed_rows (sigma : Subst n) {beta : ℝ} {ell : Fin n → ℝ}
    (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (primitive : sigma.mat.IsPrimitive)
    (lengths : sigma.LengthVec beta ell)
    {T : Finset (Overlap n)} (trap : sigma.IsTrapSet beta ell T)
    (noSeam : ∀ a ∈ T, a.2.2 ≠ 0)
    (o : Overlap n) (ho : o ∈ T) (real : sigma.RealOverlap beta ell o)
    : ∃ (d : ℕ) (root : Fin n) (N : Fin n → ℤ), ∀ Λ D₀ : ℕ, ∃ m i₀ j₀, D₀ ≤ m ∧
      Valid sigma d root N m i₀ j₀ Λ ∧ Apart sigma d root N m i₀ j₀ Λ := by
  classical
  have expands := pisot.2.1
  have hb := zero_lt_one.trans expands
  obtain ⟨I,fI,H,θ,θ0,θ1,shrink,split⟩ := full_split sigma o.1 pisot irreducible lengths
  obtain ⟨⟨B,B0,hB⟩,decay⟩ := contraction_data sigma H θ θ0 θ1 shrink
  obtain ⟨ρ,mem⟩ := sigma.iter_mem_of_isPrimitive primitive
  obtain ⟨lam,W₁,φ₁,W₁0,hφ₁,split₁⟩ := split 1
  have cutB (m r i) : ‖H (cut (sigma.iter m r) i)‖ ≤ B := by
    have h := hB 0 m r i
    simpa using h
  let roof := ∑ a : Fin n, ell a
  have cap (a : Fin n) : ell a ≤ roof :=
    Finset.single_le_sum (fun b _ => (lengths.1 b).le) (Finset.mem_univ a)
  have roof0 : 0 < roof := (lengths.1 o.1).trans_le (cap _)
  have gain (W : List (Fin n)) (i j : ℕ) (h : i+j ≤ W.length) :
      pos ell W (i+j) ≤ pos ell W i + j*roof := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [← add_assoc, pos_succ ell W _ (by omega : i+j < W.length)]
      have := ih (by omega)
      have := cap W[i+j]
      push_cast
      linarith
  have lam0 : 0 < lam := by
    by_contra! le
    obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt ((W₁*B+1)*roof/ell o.1) expands
    let W := sigma.iter m o.1
    have s := split₁ (cut W W.length)
    rw [total_cut W _ le_rfl, ← pos_cut] at s
    have a := (abs_le.mp ((hφ₁ (cut W W.length)).trans
      (mul_le_mul_of_nonneg_left (cutB m o.1 W.length) W₁0))).2
    have p := pos_nonneg ell lengths.1 W W.length
    have up := gain W 0 W.length (by omega)
    rw [zero_add, pos_zero, zero_add] at up
    have lw : pos ell W W.length = beta^m*ell o.1 := by
      rw [pos_length]; exact sigma.len_iter lengths m o.1
    have := (div_lt_iff₀ (lengths.1 o.1)).mp hm
    rw [← lw] at this
    have len : (W.length : ℝ) ≤ W₁*B := by
      have : lam * pos ell W W.length ≤ 0 := mul_nonpos_of_nonpos_of_nonneg le p
      push_cast at s
      linarith
    nlinarith
  let δ : ℝ := 1
  have δ0 : 0 < δ := one_pos
  let C₀ := W₁*(B+δ)
  have C₀0 : 0 ≤ C₀ := by positivity
  have nearLevel (E) (h : ‖H E‖ ≤ B+δ) :
      |((∑ a, (1 : Fin n → ℤ) a * E a : ℤ) : ℝ) - lam*observedLength ell E| ≤ C₀ := by
    rw [split₁ E, add_sub_cancel_left]
    exact (hφ₁ E).trans (mul_le_mul_of_nonneg_left h W₁0)
  let R := roof + 2*C₀/lam
  have R0 : 0 < R := by positivity
  have lamR : lam*R = lam*roof + 2*C₀ := by simp only [R]; field_simp
  obtain ⟨d,root,N,window⟩ := return_window sigma lengths expands H δ (decay δ δ0) trap noSeam o ho real
  refine ⟨d,root,N,fun Λ D₀ => ?_⟩
  let X := 2*R + (Λ+4)*roof
  obtain ⟨m,t₁,t₂,hm,ht₁,ht₂,fit₁,fit₂,As,Al,apart⟩ := window X D₀
  obtain ⟨A,hA⟩ : ∃ A, (sigma.mat^m) *ᵥ N = A := ⟨_,rfl⟩
  rw [hA] at As Al apart
  obtain ⟨W,hW⟩ : ∃ W, sigma.iter (d+m) root = W := ⟨_,rfl⟩
  rw [hW] at fit₁ fit₂ apart
  have Wlen : len ell W = pos ell W W.length := (pos_length ell W).symm
  rw [Wlen] at fit₁ fit₂
  have cutW (i) : ‖H (cut W i)‖ ≤ B := by rw [← hW]; exact cutB (d+m) root i
  have first (t : ℝ) (ht : 0 ≤ t) (fit : t+roof < pos ell W W.length) :
      ∃ i, i < W.length ∧ t ≤ pos ell W i ∧ pos ell W i ≤ t+roof := by
    have ex : ∃ i, t ≤ pos ell W i := ⟨W.length,by linarith⟩
    let i := Nat.find ex
    have hi : t ≤ pos ell W i := Nat.find_spec ex
    have il : i ≤ W.length := Nat.find_le (by linarith : t ≤ pos ell W W.length)
    have up : pos ell W i ≤ t+roof := by
      rcases Nat.eq_zero_or_pos i with z | z
      · rw [z, pos_zero]; linarith
      · have before := Nat.find_min ex (Nat.sub_lt z Nat.one_pos)
        rw [not_le] at before
        have e := pos_succ ell W (i-1) (by omega)
        rw [Nat.sub_add_cancel z] at e
        have := cap W[i-1]
        change pos ell W (i-1) < t at before
        linarith
    refine ⟨i,?_,hi,up⟩
    by_contra! h
    have : i = W.length := by omega
    rw [this] at up
    linarith
  have LR : 0 ≤ (Λ:ℝ)*roof := mul_nonneg (Nat.cast_nonneg _) roof0.le
  have Xe : X = 2*R + Λ*roof + 4*roof := by simp only [X]; ring
  obtain ⟨i₀,i₀W,i₀lo,i₀hi⟩ := first (t₁+R) (by linarith) (by linarith)
  obtain ⟨jl,jlW,jllo,jlhi⟩ := first t₂ ht₂ (by linarith)
  obtain ⟨jr,jrW,jrlo,jrhi⟩ := first (t₂+X-2*roof) (by linarith) (by linarith)
  obtain ⟨a,ha⟩ : ∃ a : ℤ, ∑ x, (1 : Fin n → ℤ) x * A x = a := ⟨_,rfl⟩
  have levelCut (j : ℕ) (hj : j ≤ W.length) :
      |((j:ℝ) + (a:ℝ)) - lam*(pos ell W j + (t₁-t₂))| ≤ C₀ := by
    have h := nearLevel (cut W j + A) (by
      rw [map_add]; exact (norm_add_le _ _).trans (add_le_add (cutW j) As))
    rw [row_add, total_cut W j hj, ha, length_add, ← pos_cut, Al] at h
    push_cast at h
    exact h
  have levelOwn (i : ℕ) (hi : i ≤ W.length) : |(i:ℝ) - lam*pos ell W i| ≤ C₀ := by
    have h := nearLevel (cut W i) ((cutW i).trans (by linarith))
    rw [total_cut W i hi, ← pos_cut] at h
    push_cast at h
    exact h
  have inside (s : ℕ) (hs : s ≤ Λ) : i₀+s < W.length ∧ pos ell W (i₀+s) ≤ t₁+R+roof+Λ*roof := by
    have bound (hl : i₀+s ≤ W.length) : pos ell W (i₀+s) ≤ t₁+R+roof+Λ*roof := by
      have := gain W i₀ s hl
      have : (s:ℝ)*roof ≤ Λ*roof := mul_le_mul_of_nonneg_right (by exact_mod_cast hs) roof0.le
      linarith
    have lt : i₀+s < W.length := by
      by_contra! h
      have e : W.length = i₀+(W.length-i₀) := by omega
      have g := gain W i₀ (W.length-i₀) (by omega)
      rw [← e] at g
      have : ((W.length-i₀ : ℕ):ℝ)*roof ≤ Λ*roof :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : W.length-i₀ ≤ Λ)) roof0.le
      linarith
    exact ⟨lt,bound lt.le⟩
  have i₀lev := abs_le.mp (levelOwn i₀ i₀W.le)
  have jllev := abs_le.mp (levelCut jl jlW.le)
  have jrlev := abs_le.mp (levelCut jr jrW.le)
  have lowIdx : (jl:ℤ) ≤ (i₀:ℤ) - a := by
    have r₁ : lam*(t₁+R) ≤ lam*pos ell W i₀ := mul_le_mul_of_nonneg_left i₀lo lam0.le
    have r₂ : lam*(pos ell W jl + (t₁-t₂)) ≤ lam*(t₁+roof) :=
      mul_le_mul_of_nonneg_left (by linarith) lam0.le
    have : (jl:ℝ) + a ≤ i₀ := by nlinarith [jllev.2, i₀lev.1]
    have : (jl:ℤ) + a ≤ i₀ := by exact_mod_cast this
    omega
  have highIdx (s : ℕ) (hs : s ≤ Λ) : (i₀:ℤ) + s - a ≤ jr := by
    obtain ⟨lt,ub⟩ := inside s hs
    have lev := abs_le.mp (levelOwn (i₀+s) lt.le)
    have r₁ : lam*pos ell W (i₀+s) ≤ lam*(t₁+R+roof+Λ*roof) :=
      mul_le_mul_of_nonneg_left ub lam0.le
    have r₂ : lam*(t₁+X-2*roof) ≤ lam*(pos ell W jr + (t₁-t₂)) :=
      mul_le_mul_of_nonneg_left (by linarith) lam0.le
    have r₃ : lam*(t₁+R+roof+Λ*roof) + 2*C₀ ≤ lam*(t₁+X-2*roof) := by
      rw [Xe]
      have : 0 ≤ lam*roof := (mul_pos lam0 roof0).le
      nlinarith [lamR]
    have : ((i₀+s : ℕ):ℝ) ≤ jr + a := by linarith [lev.2, jrlev.1]
    have : ((i₀+s : ℕ):ℤ) ≤ jr + a := by exact_mod_cast this
    push_cast at this
    omega
  obtain ⟨j₀,j₀e⟩ : ∃ j₀ : ℕ, (j₀:ℤ) = (i₀:ℤ)-a :=
    ⟨((i₀:ℤ)-a).toNat,Int.toNat_of_nonneg (by omega)⟩
  have jW (s : ℕ) (hs : s ≤ Λ) : jl ≤ j₀+s ∧ j₀+s ≤ jr := by
    have := highIdx s hs
    constructor <;> omega
  have jlt (s : ℕ) (hs : s ≤ Λ) : j₀+s < W.length := (jW s hs).2.trans_lt jrW
  refine ⟨m,i₀,j₀,hm,⟨by rw [hA, ha]; exact j₀e,by rw [hW]; exact (inside Λ le_rfl).1,
    by rw [hW]; exact jlt Λ le_rfl⟩,?_⟩
  intro s s' hs hs' e
  rw [hW, hA] at e
  obtain ⟨jlo,jhi⟩ := jW s' hs'
  obtain ⟨iW,ihi⟩ := inside s hs
  have p₁ := pos_mono ell lengths.1 W (show i₀ ≤ i₀+s by omega)
  have p₂ := pos_mono ell lengths.1 W jlo
  have p₃ := pos_mono ell lengths.1 W jhi
  exact apart (i₀+s) (j₀+s') iW (jlt s' hs') (by linarith) (by linarith) (by linarith)
    (by linarith) e

/-- Exact resets: a boundary of the first arm removes its finished letter from
the ancestor difference, a boundary of the second arm adds its letter. -/
theorem resets (V : List (Fin n)) (u : Fin n → ℤ) (p r : ℕ) (hp : p < V.length) (hr : r < V.length) :
    cut V r + u - cut V (p+1) = cut V r + u - cut V p - Pi.single V[p] 1 ∧
      cut V (r+1) + u - cut V p = cut V r + u - cut V p + Pi.single V[r] 1 := by
  rw [cut_succ V p hp, cut_succ V r hr]
  constructor <;> abel

set_option maxHeartbeats 2000000 in
/-- The slow zero at the start of its interval. One arm has just crossed a
supertile boundary (phase at most `L`), the retained condition holds, the slow
count is zero, and the other arm is at least `c β^k` past its own start. Every
boundary is inside the same placed range. -/
theorem localized_slow_zero (sigma : Subst n) {beta : ℝ} {ell : Fin n → ℝ}
    (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (primitive : sigma.mat.IsPrimitive)
    (lengths : sigma.LengthVec beta ell)
    (d : ℕ) (root : Fin n) (N : Fin n → ℤ)
    (C : ℕ → ℕ → ℕ → Prop) (rec : Recurrent sigma d root N C)
    (q : Fin n → ℤ) (hq : ∀ a, q a = 0 ∨ q a = 1) (K : ℕ) :
    ∃ (c : ℝ) (L k Lw M : ℕ), 0 < c ∧ K ≤ k ∧ (L:ℝ) < c*beta^k ∧
      ∀ m, M ≤ m → ∀ i₀ j₀ Λ, Valid sigma d root N m i₀ j₀ Λ → Apart sigma d root N m i₀ j₀ Λ →
      ∀ s₀, s₀+Lw ≤ Λ →
        let V := sigma.iter (d+m-k) root
        ∃ e s p r, s₀ ≤ e ∧ e ≤ s ∧ s ≤ e+L ∧ s ≤ Λ ∧ C m (i₀+s) (j₀+s) ∧
          par sigma k V (i₀+s) = p ∧ par sigma k V (j₀+s) = r ∧
          ancestorCount sigma d root N q k m (i₀+s) (j₀+s) = 0 ∧
          ((st sigma k V p = i₀+e ∧ ∃ f, s₀ ≤ f ∧ f < e ∧ st sigma k V r = j₀+f ∧
              c*beta^k ≤ (e:ℝ)-f) ∨
            (st sigma k V r = j₀+e ∧ ∃ f, s₀ ≤ f ∧ f < e ∧ st sigma k V p = i₀+f ∧
              c*beta^k ≤ (e:ℝ)-f)) := by
  classical
  have expands := pisot.2.1
  have hb := zero_lt_one.trans expands
  obtain ⟨L,Mr,recL⟩ := id rec
  obtain ⟨I,fI,H,⟨B,cutB⟩,decay,gap⟩ := phase_gap sigma root pisot irreducible lengths
  obtain ⟨c,c0,k₀,hgap⟩ := gap (2*B+1)
  obtain ⟨k₁,hk₁⟩ := pow_unbounded_of_one_lt (((L:ℝ)+1)/c) expands
  obtain ⟨k,hk,L',M',rare⟩ := add_rare_zero sigma pisot irreducible primitive lengths d root N C rec
    q hq (K+k₀+k₁+1)
  have big : (L:ℝ)+1 < c*beta^k := by
    have := hk₁.trans_le (pow_le_pow_right₀ expands.le (show k₁ ≤ k by omega))
    rw [div_lt_iff₀ c0] at this
    linarith
  obtain ⟨Ma,small⟩ := decay 1 one_pos N
  have B0 : 0 ≤ B := (norm_nonneg _).trans (cutB 0 root 0)
  let mx := ∑ a : Fin n, (sigma.iter k a).length
  have hmx (a : Fin n) : (sigma.iter k a).length ≤ mx :=
    Finset.single_le_sum (f := fun a => (sigma.iter k a).length) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ a)
  have long (a : Fin n) : (L:ℝ)+1 < (sigma.iter k a).length := by
    have h := hgap k (by omega) (Pi.single a 1) (by
      intro z; have := congrFun z a; simp at this) (by
      have e : (Pi.single a 1 : Fin n → ℤ) = cut (sigma.iter 0 a) 1 := by
        simp [cut, Subst.iter, ab_cons, ab_nil]
      rw [e]; linarith [cutB 0 a 1])
    have e : ((sigma.mat^k) *ᵥ (Pi.single a 1 : Fin n → ℤ)) = cut (sigma.iter k a) (sigma.iter k a).length := by
      have h := ab_flatMap_iter sigma k [a]
      rw [List.flatMap_singleton] at h
      have s : ab [a] = (Pi.single a 1 : Fin n → ℤ) := by rw [ab_cons, ab_nil, add_zero]
      rw [s] at h
      unfold cut
      rw [List.take_length]
      exact h.symm
    rw [e, total_cut _ _ le_rfl] at h
    simp at h
    linarith
  refine ⟨c,L,k,L'+2*mx+L+2,max (max Mr M') (k+Ma),c0,by omega,by linarith,
    fun m hm i₀ j₀ Λ valid apart s₀ hs₀ => ?_⟩
  obtain ⟨V,hV⟩ : ∃ V, sigma.iter (d+m-k) root = V := ⟨_,rfl⟩
  have whole : sigma.iter (d+m) root = V.flatMap (sigma.iter k) := by
    rw [← hV, ← sigma.iter_add, Nat.sub_add_cancel (by omega)]
  let u : Fin n → ℤ := (sigma.mat^(m-k)) *ᵥ N
  have ua : (sigma.mat^m) *ᵥ N = (sigma.mat^k) *ᵥ u := by
    simp only [u]
    rw [Matrix.mulVec_mulVec, ← pow_add, Nat.add_sub_cancel' (by omega)]
  have us : ‖H u‖ ≤ 1 := small (m-k) (by omega)
  obtain ⟨sz,sz₁,sz₂,_,zero⟩ := rare m (by omega) i₀ j₀ Λ valid (s₀+2*mx+1) (by omega)
  obtain ⟨level,iΛ,jΛ⟩ := id valid
  rw [whole] at iΛ jΛ
  rw [ua] at level
  have start (p : ℕ) (hp : p ≤ V.length) :
      ∑ a, (1 : Fin n → ℤ) a * ((sigma.mat^k) *ᵥ cut V p) a = st sigma k V p := by
    rw [← cut_st]
    apply total_cut
    rw [← st_whole]
    exact st_mono sigma k V hp
  have cutV (p) : ‖H (cut V p)‖ ≤ B := by rw [← hV]; exact cutB _ root p
  -- boundaries of opposite arms
  have opposite (p r e f : ℕ) (hp : p ≤ V.length) (hr : r ≤ V.length)
      (he : st sigma k V p = i₀+e) (hf : st sigma k V r = j₀+f) (eΛ : e ≤ Λ) (fΛ : f ≤ Λ) :
      c*beta^k ≤ |(f:ℝ)-e| := by
    have ne : cut V r + u - cut V p ≠ 0 := by
      intro z
      apply apart e f eΛ fΛ
      rw [whole, ← he, ← hf, cut_st, cut_st, ua, ← Matrix.mulVec_add, sub_eq_zero.mp z]
    have size : ‖H (cut V r + u - cut V p)‖ ≤ 2*B+1 := by
      rw [map_sub, map_add]
      have h₁ := norm_sub_le (H (cut V r) + H u) (H (cut V p))
      have h₂ := norm_add_le (H (cut V r)) (H u)
      linarith [cutV r, cutV p]
    have h := hgap k (by omega) _ ne size
    have t : ∑ x, (1 : Fin n → ℤ) x * ((sigma.mat^k) *ᵥ (cut V r + u - cut V p)) x = (f:ℤ) - e := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_add, row_sub, row_add, start r hr, start p hp, he, hf]
      push_cast
      omega
    rw [t] at h
    push_cast at h
    exact h
  obtain ⟨pl,pa,pb⟩ := par_spec sigma k V (i₀+sz) (by omega)
  obtain ⟨rl,ra,rb⟩ := par_spec sigma k V (j₀+sz) (by omega)
  obtain ⟨p,hp⟩ : ∃ p, par sigma k V (i₀+sz) = p := ⟨_,rfl⟩
  obtain ⟨r,hr⟩ : ∃ r, par sigma k V (j₀+sz) = r := ⟨_,rfl⟩
  rw [hp] at pa pb pl
  rw [hr] at ra rb rl
  have pn := st_step sigma k V p pl
  have rn := st_step sigma k V r rl
  have pm := hmx V[p]
  have rm := hmx V[r]
  obtain ⟨e₁,he₁⟩ : ∃ e, st sigma k V p = i₀+e := ⟨st sigma k V p - i₀,by omega⟩
  obtain ⟨e₂,he₂⟩ : ∃ e, st sigma k V r = j₀+e := ⟨st sigma k V r - j₀,by omega⟩
  have sep := opposite p r e₁ e₂ pl.le rl.le he₁ he₂ (by omega) (by omega)
  have Lc : (L:ℝ) < c*beta^k := by linarith
  have pos : 0 < c*beta^k := mul_pos c0 (pow_pos hb _)
  -- the next boundary on either arm is beyond the waiting time
  have nextFirst (e : ℕ) (ee : e = max e₁ e₂) : i₀+e+L < st sigma k V (p+1) := by
    by_contra! early
    obtain ⟨f,hf⟩ : ∃ f, st sigma k V (p+1) = i₀+f := ⟨st sigma k V (p+1) - i₀,by omega⟩
    rcases le_total e₂ e₁ with h | h
    · have lp : L+1 < (sigma.iter k V[p]).length := by exact_mod_cast long V[p]
      rw [max_eq_left h] at ee
      omega
    · rw [max_eq_right h] at ee
      have o := opposite (p+1) r f e₂ (by omega) rl.le hf he₂ (by omega) (by omega)
      have a₁ : e₂ ≤ f := by omega
      have a₂ : f ≤ e₂+L := by omega
      have a₁ : (e₂:ℝ) ≤ f := by exact_mod_cast a₁
      have a₂ : (f:ℝ) ≤ e₂+L := by exact_mod_cast a₂
      rw [abs_of_nonpos (by linarith)] at o
      linarith
  have nextSecond (e : ℕ) (ee : e = max e₁ e₂) : j₀+e+L < st sigma k V (r+1) := by
    by_contra! early
    obtain ⟨f,hf⟩ : ∃ f, st sigma k V (r+1) = j₀+f := ⟨st sigma k V (r+1) - j₀,by omega⟩
    rcases le_total e₁ e₂ with h | h
    · have lr : L+1 < (sigma.iter k V[r]).length := by exact_mod_cast long V[r]
      rw [max_eq_right h] at ee
      omega
    · rw [max_eq_left h] at ee
      have o := opposite p (r+1) e₁ f pl.le (by omega) he₁ hf (by omega) (by omega)
      have a₁ : e₁ ≤ f := by omega
      have a₂ : f ≤ e₁+L := by omega
      have a₁ : (e₁:ℝ) ≤ f := by exact_mod_cast a₁
      have a₂ : (f:ℝ) ≤ e₁+L := by exact_mod_cast a₂
      rw [abs_of_nonneg (by linarith)] at o
      linarith
  obtain ⟨e,ee⟩ : ∃ e, e = max e₁ e₂ := ⟨_,rfl⟩
  have n₁ := nextFirst e ee
  have n₂ := nextSecond e ee
  have le₁ : e₁ ≤ e := by rw [ee]; exact le_max_left _ _
  have le₂ : e₂ ≤ e := by rw [ee]; exact le_max_right _ _
  have eΛ : e + L ≤ Λ := by omega
  obtain ⟨s,s₁,s₂,Cs⟩ := recL m (by omega) i₀ j₀ Λ valid e eΛ
  have ps : par sigma k V (i₀+s) = p := par_unique sigma k V _ _ (by omega) (by omega) (by omega)
  have rs : par sigma k V (j₀+s) = r := par_unique sigma k V _ _ (by omega) (by omega) (by omega)
  rw [hV]
  refine ⟨e,s,p,r,by omega,s₁,s₂,by omega,Cs,ps,rs,?_,?_⟩
  · simp only [ancestorCount, hV, ps, rs, hp, hr] at zero ⊢
    exact zero
  · rcases le_total e₂ e₁ with h | h
    · left
      have ne : e₂ ≠ e₁ := by
        rintro rfl; rw [sub_self, abs_zero] at sep; linarith
      rw [max_eq_left h] at ee
      subst ee
      refine ⟨he₁,e₂,by omega,by omega,he₂,?_⟩
      have : (e₂:ℝ) ≤ e := by exact_mod_cast h
      rw [abs_of_nonpos (by linarith)] at sep
      linarith
    · right
      have ne : e₂ ≠ e₁ := by
        rintro rfl; rw [sub_self, abs_zero] at sep; linarith
      rw [max_eq_right h] at ee
      subst ee
      refine ⟨he₂,e₁,by omega,by omega,he₁,?_⟩
      have : (e₁:ℝ) ≤ e := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)] at sep
      linarith

/-- All pieces on one actual row of a realized seam-free class: the letter
slice `B`, the slow count, the boundary event, and both ancestor starts lie in
the same placed range. -/
theorem trap_row_localized (sigma : Subst n) {beta : ℝ} {ell : Fin n → ℝ}
    (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (primitive : sigma.mat.IsPrimitive)
    (lengths : sigma.LengthVec beta ell)
    {T : Finset (Overlap n)} (trap : sigma.IsTrapSet beta ell T)
    (noSeam : ∀ a ∈ T, a.2.2 ≠ 0)
    (o : Overlap n) (ho : o ∈ T) (real : sigma.RealOverlap beta ell o)
    (q q' : Fin n → ℤ) (hq : ∀ a, q a = 0 ∨ q a = 1) (hq' : ∀ a, q' a = 0 ∨ q' a = 1) (K : ℕ) :
    ∃ (d : ℕ) (root : Fin n) (N : Fin n → ℤ) (c : ℝ) (L k m i₀ j₀ Λ e s p r : ℕ),
      0 < c ∧ K ≤ k ∧ (L:ℝ) < c*beta^k ∧ Valid sigma d root N m i₀ j₀ Λ ∧
      Apart sigma d root N m i₀ j₀ Λ ∧ e ≤ s ∧ s ≤ e+L ∧ s ≤ Λ ∧
      ∑ x, q x * (cut (sigma.iter (d+m) root) (j₀+s) + (sigma.mat^m) *ᵥ N -
        cut (sigma.iter (d+m) root) (i₀+s)) x = 0 ∧
      par sigma k (sigma.iter (d+m-k) root) (i₀+s) = p ∧
      par sigma k (sigma.iter (d+m-k) root) (j₀+s) = r ∧
      ancestorCount sigma d root N q' k m (i₀+s) (j₀+s) = 0 ∧
      ((st sigma k (sigma.iter (d+m-k) root) p = i₀+e ∧ ∃ f, f < e ∧
          st sigma k (sigma.iter (d+m-k) root) r = j₀+f ∧ c*beta^k ≤ (e:ℝ)-f) ∨
        (st sigma k (sigma.iter (d+m-k) root) r = j₀+e ∧ ∃ f, f < e ∧
          st sigma k (sigma.iter (d+m-k) root) p = i₀+f ∧ c*beta^k ≤ (e:ℝ)-f)) := by
  obtain ⟨d,root,N,rows⟩ := placed_rows sigma pisot irreducible primitive lengths trap noSeam o ho real
  have recB : Recurrent sigma d root N (fun m i j => ∑ x, q x *
      (cut (sigma.iter (d+m) root) j + (sigma.mat^m) *ᵥ N - cut (sigma.iter (d+m) root) i) x = 0) :=
    letter_slice sigma pisot irreducible primitive lengths d root N q hq
  obtain ⟨c,L,k,Lw,M,c0,hk,Lc,main⟩ := localized_slow_zero sigma pisot irreducible primitive lengths
    d root N _ recB q' hq' K
  obtain ⟨m,i₀,j₀,hm,valid,apart⟩ := rows Lw M
  obtain ⟨e,s,p,r,_,h₁,h₂,h₃,hC,hp,hr,hz,side⟩ := main m hm i₀ j₀ Lw valid apart 0 (by omega)
  refine ⟨d,root,N,c,L,k,m,i₀,j₀,Lw,e,s,p,r,c0,hk,Lc,valid,apart,h₁,h₂,h₃,hC,hp,hr,hz,?_⟩
  rcases side with ⟨a,f,_,x,y,z⟩ | ⟨a,f,_,x,y,z⟩
  · exact Or.inl ⟨a,f,x,y,z⟩
  · exact Or.inr ⟨a,f,x,y,z⟩

end PisotSpec.BoundaryLocalization
