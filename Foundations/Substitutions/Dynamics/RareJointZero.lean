import Foundations.Substitutions.Dynamics.LevelBalance

/-! Simultaneous balance at separated source depths.

Both arms are read in one source word `W` at the index difference fixed by the
original anchor. Let `C` be any set of matched indices returning within `L`.
A count of depth `k` ancestors with blocks much longer than `L` jumps by at
most one between points of `C`, and a near maximum at an ancestor start lasts
longer than `L`, on each arm separately. So the count vanishes on `C`. -/

namespace PisotSpec.RareJointZero

open Matrix Subst NonunitReturnSeparation OrderedSourceRefinement StaggeredReturnFamily
open OrderedResidueSupport OrderedShiftTurns ExposedPairExclusion DigitOccupancy SignedBlockBudget
open NormGapPacking LevelBalance

variable {n : ℕ}

/-- Crossing zero on a retained set with bounded returns and unit jumps. -/
theorem passes_zero_on (C : ℕ → Prop) (G : ℕ → ℤ) (L : ℕ) (a b : ℕ)
    (back : ∀ s₀, a ≤ s₀ → s₀+L ≤ b → ∃ s, s₀ ≤ s ∧ s ≤ s₀+L ∧ C s)
    (jump : ∀ s s', a ≤ s → s < s' → s' ≤ s+L+1 → s' ≤ b → |G s' - G s| ≤ 1)
    (x y : ℕ) (ax : a ≤ x) (ay : a ≤ y) (xb : x ≤ b) (yb : y ≤ b) (hx : C x) (hy : C y)
    (low : G x ≤ 0) (high : 0 ≤ G y) :
    ∃ s, a ≤ s ∧ s ≤ b ∧ C s ∧ G s = 0 := by
  classical
  have key (G : ℕ → ℤ)
      (jump : ∀ s s', a ≤ s → s < s' → s' ≤ s+L+1 → s' ≤ b → |G s' - G s| ≤ 1)
      (x y : ℕ) (ax : a ≤ x) (yb : y ≤ b) (hx : C x) (hy : C y) (xy : x ≤ y)
      (low : G x ≤ 0) (high : 0 ≤ G y) : ∃ s, a ≤ s ∧ s ≤ b ∧ C s ∧ G s = 0 := by
    let Pr : ℕ → Prop := fun s => x ≤ s ∧ C s ∧ G s ≤ 0
    let z := Nat.findGreatest Pr y
    have hz : Pr z := Nat.findGreatest_spec (m := x) xy ⟨le_rfl,hx,low⟩
    have zy : z ≤ y := Nat.findGreatest_le y
    have above (s : ℕ) (zs : z < s) (sy : s ≤ y) (cs : C s) : 0 < G s := by
      by_contra! h
      exact Nat.findGreatest_is_greatest zs sy ⟨hz.1.trans zs.le,cs,h⟩
    rcases eq_or_lt_of_le zy with e | lt
    · exact ⟨y,ax.trans xy,yb,hy,le_antisymm (by have := hz.2.2; rwa [e] at this) high⟩
    · obtain ⟨z',l,u,cz,zb⟩ : ∃ z', z < z' ∧ z' ≤ z+L+1 ∧ C z' ∧ z' ≤ y := by
        by_cases room : z+1+L ≤ y
        · obtain ⟨s,h₁,h₂,h₃⟩ := back (z+1) (by have := hz.1; omega) (by omega)
          exact ⟨s,by omega,by omega,h₃,by omega⟩
        · exact ⟨y,lt,by omega,hy,le_rfl⟩
      have up := above z' l zb cz
      have j := abs_le.mp (jump z z' (ax.trans hz.1) l u (zb.trans yb))
      exact ⟨z,ax.trans hz.1,zy.trans yb,hz.2.1,by have := hz.2.2; omega⟩
  rcases le_total x y with h | h
  · exact key G jump x y ax yb hx hy h low high
  · obtain ⟨s,h₁,h₂,h₃,h₄⟩ := key (fun s => -G s) (fun s s' h₁ h₂ h₃ h₄ => by
      have := jump s s' h₁ h₂ h₃ h₄
      rw [abs_le] at this ⊢; constructor <;> omega) y x ay xb hy hx h (by simpa using high)
      (by simpa using low)
    exact ⟨s,h₁,h₂,h₃,by simpa using h₄⟩

/-- Index of the depth `t` ancestor of a cut. -/
def par (sigma : Subst n) (t : ℕ) (V : List (Fin n)) (i : ℕ) : ℕ :=
  Nat.findGreatest (fun q => st sigma t V q ≤ i) V.length

theorem st_whole (sigma : Subst n) (t : ℕ) (V : List (Fin n)) :
    st sigma t V V.length = (V.flatMap (sigma.iter t)).length := by
  rw [st, List.take_length]

theorem par_spec (sigma : Subst n) (t : ℕ) (V : List (Fin n)) (i : ℕ)
    (h : i < (V.flatMap (sigma.iter t)).length) :
    par sigma t V i < V.length ∧ st sigma t V (par sigma t V i) ≤ i ∧
      i < st sigma t V (par sigma t V i + 1) := by
  have spec : st sigma t V (par sigma t V i) ≤ i :=
    Nat.findGreatest_spec (P := fun q => st sigma t V q ≤ i) (m := 0) (Nat.zero_le _)
      (by simp [st])
  have lt : par sigma t V i < V.length := by
    by_contra! ge
    have e : par sigma t V i = V.length := le_antisymm (Nat.findGreatest_le _) ge
    rw [e, st_whole] at spec
    omega
  refine ⟨lt,spec,?_⟩
  by_contra! ge
  exact Nat.findGreatest_is_greatest (P := fun q => st sigma t V q ≤ i) (Nat.lt_succ_self _) lt ge

theorem par_unique (sigma : Subst n) (t : ℕ) (V : List (Fin n)) (i q : ℕ)
    (h : i < (V.flatMap (sigma.iter t)).length) (lo : st sigma t V q ≤ i)
    (hi : i < st sigma t V (q+1)) : par sigma t V i = q := by
  obtain ⟨_,a,b⟩ := par_spec sigma t V i h
  rcases lt_trichotomy (par sigma t V i) q with c | c | c
  · have := st_mono sigma t V (Nat.succ_le_of_lt c)
    rw [Nat.succ_eq_add_one] at this; omega
  · exact c
  · have := st_mono sigma t V (Nat.succ_le_of_lt c)
    rw [Nat.succ_eq_add_one] at this; omega

/-- A move shorter than every block changes the ancestor by at most one. -/
theorem par_move (sigma : Subst n) (t : ℕ) (V : List (Fin n)) (D i Δ : ℕ)
    (long : ∀ a, D ≤ (sigma.iter t a).length) (hΔ : Δ ≤ D)
    (h : i+Δ < (V.flatMap (sigma.iter t)).length) :
    par sigma t V (i+Δ) = par sigma t V i ∨
      (par sigma t V (i+Δ) = par sigma t V i + 1) := by
  obtain ⟨lt,a,b⟩ := par_spec sigma t V i (by omega)
  by_cases c : i+Δ < st sigma t V (par sigma t V i + 1)
  · exact Or.inl (par_unique sigma t V _ _ h (by omega) c)
  · right
    have lt' : par sigma t V i + 1 < V.length := by
      by_contra! ge
      have e : par sigma t V i + 1 = V.length := by omega
      rw [e, st_whole] at c
      omega
    refine par_unique sigma t V _ _ h (by omega) ?_
    rw [st_step sigma t V _ lt']
    have := long V[par sigma t V i + 1]
    omega

theorem cut_st (sigma : Subst n) (t : ℕ) (V : List (Fin n)) (q : ℕ) :
    cut (V.flatMap (sigma.iter t)) (st sigma t V q) = (sigma.mat^t) *ᵥ cut V q := by
  have split : V.flatMap (sigma.iter t) =
      (V.take q).flatMap (sigma.iter t) ++ (V.drop q).flatMap (sigma.iter t) := by
    rw [← List.flatMap_append, List.take_append_drop]
  unfold cut st
  rw [split, List.take_left, ab_flatMap_iter]

/-- Two matched index ranges in one deep word, with the anchor `M^m N`. -/
def Valid (sigma : Subst n) (d : ℕ) (root : Fin n) (N : Fin n → ℤ) (m i₀ j₀ Λ : ℕ) : Prop :=
  (j₀ : ℤ) = i₀ - ∑ x, (1 : Fin n → ℤ) x * ((sigma.mat^m) *ᵥ N) x ∧
    i₀+Λ < (sigma.iter (d+m) root).length ∧ j₀+Λ < (sigma.iter (d+m) root).length

/-- A condition on matched cuts that returns within a fixed number of steps. -/
def Recurrent (sigma : Subst n) (d : ℕ) (root : Fin n) (N : Fin n → ℤ)
    (C : ℕ → ℕ → ℕ → Prop) : Prop :=
  ∃ L M, ∀ m, M ≤ m → ∀ i₀ j₀ Λ, Valid sigma d root N m i₀ j₀ Λ → ∀ s₀, s₀+L ≤ Λ →
    ∃ s, s₀ ≤ s ∧ s ≤ s₀+L ∧ C m (i₀+s) (j₀+s)

/-- Difference of the two arms' counts of depth `k` ancestors in `q`, with the
anchor refined to the ancestor depth. -/
def ancestorCount (sigma : Subst n) (d : ℕ) (root : Fin n) (N q : Fin n → ℤ) (k m i j : ℕ) : ℤ :=
  let V := sigma.iter (d+m-k) root
  ∑ x, q x * cut V (par sigma k V j) x + ∑ x, q x * ((sigma.mat^(m-k)) *ᵥ N) x -
    ∑ x, q x * cut V (par sigma k V i) x

set_option maxHeartbeats 2000000 in
/-- One step: any recurrent condition can be combined with the vanishing of a
sufficiently deep ancestor count, at a depth above any prescribed bound. -/
theorem add_rare_zero (sigma : Subst n) {beta : ℝ} {ell : Fin n → ℝ}
    (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (primitive : sigma.mat.IsPrimitive)
    (lengths : sigma.LengthVec beta ell)
    (d : ℕ) (root : Fin n) (N : Fin n → ℤ)
    (C : ℕ → ℕ → ℕ → Prop) (rec : Recurrent sigma d root N C)
    (q : Fin n → ℤ) (hq : ∀ a, q a = 0 ∨ q a = 1) (K : ℕ) :
    ∃ k, K ≤ k ∧ Recurrent sigma d root N
      (fun m i j => C m i j ∧ ancestorCount sigma d root N q k m i j = 0) := by
  classical
  have expands := pisot.2.1
  have hb := zero_lt_one.trans expands
  obtain ⟨L,Mr,rec⟩ := rec
  obtain ⟨I,fI,H,θ,θ0,θ1,shrink,split⟩ := full_split sigma root pisot irreducible lengths
  obtain ⟨⟨B,B0,hB⟩,decay⟩ := contraction_data sigma H θ θ0 θ1 shrink
  obtain ⟨ρ,mem⟩ := sigma.iter_mem_of_isPrimitive primitive
  obtain ⟨lam,W₁,φ₁,W₁0,hφ₁,split₁⟩ := split 1
  obtain ⟨c,W₂,φ₂,W₂0,hφ₂,split₂⟩ := split q
  have cutB (m r i) : ‖H (cut (sigma.iter m r) i)‖ ≤ B := by
    have h := hB 0 m r i
    simpa using h
  let roof := ∑ a : Fin n, ell a
  have cap (a : Fin n) : ell a ≤ roof :=
    Finset.single_le_sum (fun b _ => (lengths.1 b).le) (Finset.mem_univ a)
  have roof0 : 0 < roof := (lengths.1 root).trans_le (cap _)
  have lenUp (W : List (Fin n)) : len ell W ≤ W.length * roof := by
    unfold len
    induction W with
    | nil => simp
    | cons x W ih =>
      rw [List.map_cons, List.sum_cons, List.length_cons]
      push_cast
      linarith [cap x]
  have posMass (p : Fin n → ℤ) (c W : ℝ) (φ : (Fin n → ℤ) →+ ℝ) (W0 : 0 ≤ W)
      (hφ : ∀ E, |φ E| ≤ W * ‖H E‖)
      (sp : ∀ E, ((∑ a, p a * E a : ℤ) : ℝ) = c * observedLength ell E + φ E)
      (m : ℕ) : ((∑ a, p a * cut (sigma.iter m root) (sigma.iter m root).length a : ℤ) : ℝ) ≤
        c * (beta^m*ell root) + W*B := by
    rw [sp, ← pos_cut, pos_length]
    have e := sigma.len_iter lengths m root
    unfold len at e
    rw [e]
    have := (abs_le.mp ((hφ (cut (sigma.iter m root) (sigma.iter m root).length)).trans
      (mul_le_mul_of_nonneg_left (cutB m root _) W0))).2
    linarith
  have lam0 : 0 < lam := by
    by_contra! le
    obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt ((W₁*B+1)*roof/ell root) expands
    have s := posMass 1 lam W₁ φ₁ W₁0 hφ₁ split₁ m
    rw [total_cut _ _ le_rfl] at s
    have up := lenUp (sigma.iter m root)
    rw [sigma.len_iter lengths m root] at up
    have := (div_lt_iff₀ (lengths.1 root)).mp hm
    have neg : lam * (beta^m*ell root) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg le (mul_nonneg (pow_nonneg hb.le _) (lengths.1 _).le)
    push_cast at s
    nlinarith
  have c0 : 0 ≤ c := by
    by_contra! neg
    obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt ((W₂*B+1)/(-c*ell root)) expands
    have s := posMass q c W₂ φ₂ W₂0 hφ₂ split₂ m
    have nonneg : (0:ℝ) ≤ ((∑ a, q a * cut (sigma.iter m root) (sigma.iter m root).length a : ℤ) : ℝ) := by
      have : 0 ≤ ∑ a, q a * cut (sigma.iter m root) (sigma.iter m root).length a := by
        refine Finset.sum_nonneg fun a _ => mul_nonneg ?_ ?_
        · rcases hq a with h | h <;> rw [h] <;> norm_num
        · simp [cut, ab]
      exact_mod_cast this
    have := (div_lt_iff₀ (mul_pos (neg_pos.mpr neg) (lengths.1 root))).mp hm
    nlinarith
  obtain ⟨a₀,_,least⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin n)) ell
    ⟨root,Finset.mem_univ _⟩
  let μ := ell a₀
  have μ0 : 0 < μ := lengths.1 _
  let Y : ℝ := (2*L+2)*roof/μ + 4*c*(L+1)/lam
  have Y₁ : 0 ≤ (2*(L:ℝ)+2)*roof/μ := by positivity
  have Y₂ : 0 ≤ 4*c*((L:ℝ)+1)/lam := by positivity
  obtain ⟨k₀,hk₀⟩ := pow_unbounded_of_one_lt Y expands
  let k := max K k₀
  have hk : Y < beta^k := hk₀.trans_le (pow_le_pow_right₀ expands.le (le_max_right _ _))
  have bk : 0 < beta^k := pow_pos hb _
  have long (a : Fin n) : 2*L+2 ≤ (sigma.iter k a).length := by
    have up := lenUp (sigma.iter k a)
    rw [sigma.len_iter lengths k a] at up
    have low : beta^k*μ ≤ beta^k*ell a :=
      mul_le_mul_of_nonneg_left (least a (Finset.mem_univ _)) bk.le
    have : (2*(L:ℝ)+2)*roof/μ < beta^k := by simp only [Y] at hk; linarith
    rw [div_lt_iff₀ μ0] at this
    have : (2*(L:ℝ)+2)*roof < ((sigma.iter k a).length:ℝ)*roof := by linarith
    have := lt_of_mul_lt_mul_right this roof0.le
    exact_mod_cast this.le
  let f : ℝ := c/(lam*beta^k)
  have f0 : 0 ≤ f := by positivity
  have fL : f*L ≤ 1/4 := by
    have : 4*c*((L:ℝ)+1)/lam < beta^k := by simp only [Y] at hk; linarith
    rw [div_lt_iff₀ lam0] at this
    simp only [f]
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (mul_pos lam0 bk) (by norm_num)]
    nlinarith
  refine ⟨k,le_max_left _ _,?_⟩
  -- the bounded height of an ancestor
  let ψ : (Fin n → ℤ) →+ ℝ :=
    { toFun := fun E => φ₂ E - f * φ₁ ((sigma.mat^k) *ᵥ E)
      map_zero' := by simp
      map_add' := fun D E => by rw [Matrix.mulVec_add, map_add, map_add]; ring }
  let Wc := W₂ + f*W₁
  have Wc0 : 0 ≤ Wc := by positivity
  have powH (E) : ‖H ((sigma.mat^k) *ᵥ E)‖ ≤ ‖H E‖ := by
    have step (s : ℕ) : ‖H ((sigma.mat^s) *ᵥ E)‖ ≤ ‖H E‖ := by
      induction s with
      | zero => simp
      | succ s ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec]
        refine (shrink _).trans (le_trans ?_ ih)
        exact mul_le_of_le_one_left (norm_nonneg _) θ1.le
    exact step k
  have ψle (E) : |ψ E| ≤ Wc * ‖H E‖ := by
    change |φ₂ E - f * φ₁ ((sigma.mat^k) *ᵥ E)| ≤ _
    calc
      _ ≤ |φ₂ E| + |f * φ₁ ((sigma.mat^k) *ᵥ E)| := abs_sub _ _
      _ ≤ W₂*‖H E‖ + f*(W₁*‖H E‖) := by
        rw [abs_mul, abs_of_nonneg f0]
        exact add_le_add (hφ₂ E) (mul_le_mul_of_nonneg_left
          ((hφ₁ _).trans (mul_le_mul_of_nonneg_left (powH E) W₁0)) f0)
      _ = _ := by simp only [Wc]; ring
  have lenPow (E) : observedLength ell ((sigma.mat^k) *ᵥ E) = beta^k * observedLength ell E := by
    have one (D : Fin n → ℤ) : observedLength ell (sigma.mat *ᵥ D) = beta * observedLength ell D := by
      simp only [observedLength, Matrix.mulVec, dotProduct]
      push_cast
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      have := lengths.2 b
      calc
        _ = (∑ a, ell a * (sigma.mat a b : ℝ)) * D b := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => by ring
        _ = _ := by rw [← this]; ring
    have step (s : ℕ) : observedLength ell ((sigma.mat^s) *ᵥ E) = beta^s * observedLength ell E := by
      induction s with
      | zero => simp
      | succ s ih => rw [pow_succ', ← Matrix.mulVec_mulVec, one, ih, pow_succ']; ring
    exact step k
  have rowψ (E) : ((∑ a, q a * E a : ℤ) : ℝ) =
      ψ E + f * ((∑ a, (1 : Fin n → ℤ) a * ((sigma.mat^k) *ᵥ E) a : ℤ) : ℝ) := by
    rw [split₂, split₁, lenPow]
    change _ = φ₂ E - f * φ₁ ((sigma.mat^k) *ᵥ E) + _
    have : f * (lam * (beta^k * observedLength ell E)) = c * observedLength ell E := by
      simp only [f]; field_simp
    linarith
  obtain ⟨Lp,Mp,top⟩ : ∃ L M, ∀ m, M ≤ m → ∀ r i, i+L ≤ (sigma.iter m r).length →
      ∃ j, i ≤ j ∧ j ≤ i+L ∧ ∀ m', M ≤ m' → ∀ r' j',
        ψ (cut (sigma.iter m' r') j') ≤ ψ (cut (sigma.iter m r) j) + 1/4 := by
    apply window_top sigma ψ (Wc*B)
      (fun m r i => (ψle _).trans (mul_le_mul_of_nonneg_left (cutB m r i) Wc0)) ?_ ρ
      (fun a b => mem b a) root (1/4) (by norm_num)
    intro ε hε
    obtain ⟨K,hK⟩ := exists_pow_lt_of_lt_one (show 0 < ε/(Wc*B+1) by positivity) θ1
    refine ⟨K,fun k hk m r i => (ψle _).trans ?_⟩
    have p := (pow_le_pow_of_le_one θ0 θ1.le hk).trans hK.le
    calc
      _ ≤ Wc*(θ^k*B) := mul_le_mul_of_nonneg_left (hB k m r i) Wc0
      _ = θ^k*(Wc*B) := by ring
      _ ≤ ε/(Wc*B+1)*(Wc*B) := mul_le_mul_of_nonneg_right p (by positivity)
      _ ≤ ε := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith [mul_nonneg Wc0 B0]
  obtain ⟨Ma,small⟩ := decay (1/(4*(Wc+1))) (by positivity) N
  let mx := ∑ a : Fin n, (sigma.iter k a).length
  have hmx (a : Fin n) : (sigma.iter k a).length ≤ mx :=
    Finset.single_le_sum (f := fun a => (sigma.iter k a).length) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ a)
  let L' := (Lp+2)*mx + 2*L + 2
  refine ⟨L',max Mr (k+Mp+Ma),fun m hm i₀ j₀ Λ valid s₀ hs₀ => ?_⟩
  obtain ⟨level,iΛ,jΛ⟩ := id valid
  obtain ⟨V,hV⟩ : ∃ V, sigma.iter (d+m-k) root = V := ⟨_,rfl⟩
  have whole : sigma.iter (d+m) root = V.flatMap (sigma.iter k) := by
    rw [← hV, ← sigma.iter_add, Nat.sub_add_cancel (by omega)]
  rw [whole] at iΛ jΛ
  let u : Fin n → ℤ := (sigma.mat^(m-k)) *ᵥ N
  have ua : (sigma.mat^m) *ᵥ N = (sigma.mat^k) *ᵥ u := by
    simp only [u]
    rw [Matrix.mulVec_mulVec, ← pow_add, Nat.add_sub_cancel' (by omega)]
  rw [ua] at level
  have ψu : |ψ u| ≤ 1/4 := by
    refine (ψle u).trans ((mul_le_mul_of_nonneg_left (small (m-k) (by omega)) Wc0).trans ?_)
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  let G (s : ℕ) : ℤ := ancestorCount sigma d root N q k m (i₀+s) (j₀+s)
  have Gdef (s : ℕ) : G s = ∑ x, q x * cut V (par sigma k V (j₀+s)) x + ∑ x, q x * u x -
      ∑ x, q x * cut V (par sigma k V (i₀+s)) x := by
    simp only [G, ancestorCount, hV]; rfl
  have startTotal (p : ℕ) (hp : p ≤ V.length) :
      ∑ a, (1 : Fin n → ℤ) a * ((sigma.mat^k) *ᵥ cut V p) a = st sigma k V p := by
    rw [← cut_st]
    apply total_cut
    rw [← st_whole]
    exact st_mono sigma k V hp
  have Gval (s : ℕ) (hs : s ≤ Λ) : (G s : ℝ) =
      ψ (cut V (par sigma k V (j₀+s))) + ψ u - ψ (cut V (par sigma k V (i₀+s))) +
        f*(((i₀+s : ℕ):ℝ) - st sigma k V (par sigma k V (i₀+s))) -
        f*(((j₀+s : ℕ):ℝ) - st sigma k V (par sigma k V (j₀+s))) := by
    have pi := (par_spec sigma k V (i₀+s) (by omega)).1
    have pj := (par_spec sigma k V (j₀+s) (by omega)).1
    rw [Gdef]
    push_cast
    have r₁ := rowψ (cut V (par sigma k V (j₀+s)))
    have r₂ := rowψ u
    have r₃ := rowψ (cut V (par sigma k V (i₀+s)))
    rw [startTotal _ pj.le] at r₁
    rw [startTotal _ pi.le] at r₃
    have lv : ((∑ a, (1 : Fin n → ℤ) a * ((sigma.mat^k) *ᵥ u) a : ℤ) : ℝ) = (i₀:ℝ) - j₀ := by
      have : ∑ a, (1 : Fin n → ℤ) a * ((sigma.mat^k) *ᵥ u) a = (i₀:ℤ) - j₀ := by omega
      rw [this]; push_cast; ring
    rw [lv] at r₂
    push_cast at r₁ r₂ r₃ ⊢
    rw [r₁, r₂, r₃]
    ring
  -- a near maximal ancestor start on one arm
  have exposed (a₀ : ℕ) (ha : a₀+Λ < (V.flatMap (sigma.iter k)).length) :
      ∃ x p, s₀ ≤ x ∧ x+L ≤ s₀+L' ∧ p < V.length ∧ a₀+x = st sigma k V p ∧
        (∀ m' r' j', Mp ≤ m' → ψ (cut (sigma.iter m' r') j') ≤ ψ (cut V p) + 1/4) ∧
        ∀ s, x ≤ s → s ≤ x+L → par sigma k V (a₀+s) = p := by
    let i := a₀+s₀
    have iW : i+L' < (V.flatMap (sigma.iter k)).length := by omega
    obtain ⟨pl,pa,pb⟩ := par_spec sigma k V i (by omega)
    let p₀ := par sigma k V i + 1
    have grow (r : ℕ) (h : p₀+r ≤ V.length) : st sigma k V (p₀+r) ≤ i + (r+1)*mx := by
      induction r with
      | zero =>
        have s1 := st_step sigma k V _ pl
        have := hmx V[par sigma k V i]
        change st sigma k V (par sigma k V i + 1) ≤ _
        rw [s1]
        omega
      | succ r ih =>
        rw [← add_assoc, st_step sigma k V _ (by omega : p₀+r < V.length)]
        have := ih (by omega)
        have := hmx V[p₀+r]
        have e : (r+1+1)*mx = (r+1)*mx + mx := by ring
        omega
    have e₂ : (Lp+2)*mx = (Lp+1)*mx + mx := by ring
    have room : p₀+Lp < V.length := by
      by_contra! ge
      obtain ⟨r,hr⟩ : ∃ r, V.length = p₀+r := ⟨V.length-p₀,by omega⟩
      have g := grow r (by omega)
      rw [← hr, st_whole] at g
      have : (r+1)*mx ≤ (Lp+1)*mx := Nat.mul_le_mul_right _ (by omega)
      simp only [L'] at iW
      omega
    obtain ⟨p,lo,hi,best⟩ := top (d+m-k) (by omega) root p₀ (by rw [hV]; omega)
    rw [hV] at best
    have s₁ := st_mono sigma k V lo
    have s₂ := st_mono sigma k V hi
    have s₃ := grow Lp room.le
    have pV : p < V.length := by omega
    have start : i < st sigma k V p := lt_of_lt_of_le pb s₁
    refine ⟨st sigma k V p - a₀,p,by omega,by simp only [L']; omega,pV,by omega,
      fun m' r' j' h => best m' h r' j',fun s hs₁ hs₂ => ?_⟩
    have ln := long V[p]
    have nx := st_step sigma k V p pV
    apply par_unique sigma k V
    · have tot := st_mono sigma k V (Nat.succ_le_of_lt pV)
      rw [Nat.succ_eq_add_one, st_whole] at tot
      omega
    · omega
    · omega
  have parBound (a : ℕ) (ψt : ℝ) (h : ∀ m' r' j', Mp ≤ m' →
      ψ (cut (sigma.iter m' r') j') ≤ ψt + 1/4) : ψ (cut V (par sigma k V a)) ≤ ψt + 1/4 := by
    have := h (d+m-k) root (par sigma k V a) (by omega)
    rwa [hV] at this
  have recS := rec m (by omega) i₀ j₀ Λ valid
  have fnn (s a : ℕ) (h : a+s < (V.flatMap (sigma.iter k)).length) :
      0 ≤ f*(((a+s : ℕ):ℝ) - st sigma k V (par sigma k V (a+s))) := by
    have := (par_spec sigma k V (a+s) h).2.1
    exact mul_nonneg f0 (sub_nonneg.mpr (by exact_mod_cast this))
  have fsm (s a x p : ℕ) (start : a+x = st sigma k V p) (h : s ≤ x+L) :
      f*(((a+s : ℕ):ℝ) - st sigma k V p) ≤ 1/4 := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ f0) fL
    have : a+s ≤ st sigma k V p + L := by omega
    have : ((a+s : ℕ):ℝ) ≤ st sigma k V p + L := by exact_mod_cast this
    linarith
  obtain ⟨x,px,x₁,x₂,_,xs,xt,xp⟩ := exposed i₀ iΛ
  obtain ⟨y,py,y₁,y₂,_,ys,yt,yp⟩ := exposed j₀ jΛ
  obtain ⟨sx,sx₁,sx₂,Cx⟩ := recS x (by omega)
  obtain ⟨sy,sy₁,sy₂,Cy⟩ := recS y (by omega)
  have ab' := abs_le.mp ψu
  have low : G sx ≤ 0 := by
    have v := Gval sx (by omega)
    have b := parBound (j₀+sx) _ xt
    have n1 := fnn sx j₀ (by omega)
    have n2 := fsm sx i₀ x px xs sx₂
    rw [xp sx sx₁ sx₂] at v
    have : (G sx : ℝ) < 1 := by linarith
    have : G sx < 1 := by exact_mod_cast this
    omega
  have high : 0 ≤ G sy := by
    have v := Gval sy (by omega)
    have b := parBound (i₀+sy) _ yt
    have n1 := fnn sy i₀ (by omega)
    have n2 := fsm sy j₀ y py ys sy₂
    rw [yp sy sy₁ sy₂] at v
    have : (-1:ℝ) < G sy := by linarith
    have : (-1:ℤ) < G sy := by exact_mod_cast this
    omega
  have jump (s s' : ℕ) (_ : s₀ ≤ s) (lt : s < s') (near : s' ≤ s+L+1) (hb' : s' ≤ s₀+L') :
      |G s' - G s| ≤ 1 := by
    obtain ⟨Δ,rfl⟩ := Nat.exists_eq_add_of_le lt.le
    have arm (a : ℕ) (h : a+(s+Δ) < (V.flatMap (sigma.iter k)).length) :
        ∃ t : ℤ, 0 ≤ t ∧ t ≤ 1 ∧ ∑ x, q x * cut V (par sigma k V (a+(s+Δ))) x =
          ∑ x, q x * cut V (par sigma k V (a+s)) x + t := by
      have mv := par_move sigma k V (2*L+2) (a+s) Δ long (by omega) (by rw [add_assoc]; exact h)
      rw [add_assoc] at mv
      rcases mv with e | e
      · exact ⟨0,le_rfl,by norm_num,by rw [e, add_zero]⟩
      · have pl := (par_spec sigma k V (a+s) (by omega)).1
        refine ⟨q V[par sigma k V (a+s)],?_,?_,?_⟩
        · rcases hq V[par sigma k V (a+s)] with h | h <;> rw [h] <;> norm_num
        · rcases hq V[par sigma k V (a+s)] with h | h <;> rw [h] <;> norm_num
        · rw [e, cut_succ V _ pl, row_add, row_single]
    obtain ⟨t₁,a₁,b₁,e₁⟩ := arm i₀ (by omega)
    obtain ⟨t₂,a₂,b₂,e₂⟩ := arm j₀ (by omega)
    rw [Gdef, Gdef, e₁, e₂, abs_le]
    constructor <;> linarith
  obtain ⟨s,h₁,h₂,h₃,h₄⟩ := passes_zero_on (fun s => C m (i₀+s) (j₀+s)) G L s₀ (s₀+L')
    (fun t _ ht => recS t (by omega)) jump sx sy (by omega) (by omega) (by omega) (by omega)
    Cx Cy low high
  exact ⟨s,h₁,h₂,h₃,h₄⟩

/-- Finitely many ancestor counts, each at its own depth, vanish together.
These are separate observables. They are not extra vanishing coordinates of
the fine difference `E`; see `fine_parent` for the exact relation. -/
theorem many_rare_zeros (sigma : Subst n) {beta : ℝ} {ell : Fin n → ℝ}
    (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (primitive : sigma.mat.IsPrimitive)
    (lengths : sigma.LengthVec beta ell)
    (d : ℕ) (root : Fin n) (N : Fin n → ℤ)
    (C : ℕ → ℕ → ℕ → Prop) (rec : Recurrent sigma d root N C) (K : ℕ)
    (rows : List (Fin n → ℤ)) (hrows : ∀ q ∈ rows, ∀ a, q a = 0 ∨ q a = 1) :
    ∃ ks : List ℕ, ks.length = rows.length ∧ (∀ k ∈ ks, K ≤ k) ∧ ks.Pairwise (· > ·) ∧
      Recurrent sigma d root N (fun m i j => C m i j ∧
        ∀ p ∈ rows.zip ks, ancestorCount sigma d root N p.1 p.2 m i j = 0) := by
  induction rows with
  | nil =>
    refine ⟨[],rfl,by simp,List.Pairwise.nil,?_⟩
    simpa using rec
  | cons q rows ih =>
    obtain ⟨ks,len,lo,pw,r⟩ := ih fun q' h => hrows q' (List.mem_cons_of_mem _ h)
    obtain ⟨k,hk,r'⟩ := add_rare_zero sigma pisot irreducible primitive lengths d root N _ r q
      (hrows q List.mem_cons_self) (K + ks.sum + 1)
    refine ⟨k::ks,by simp [len],?_,?_,?_⟩
    · intro k' h
      rcases List.mem_cons.mp h with rfl | h
      · omega
      · exact lo k' h
    · refine List.pairwise_cons.mpr ⟨fun k' h => ?_,pw⟩
      have := List.single_le_sum (l := ks) (fun _ _ => Nat.zero_le _) k' h
      omega
    · obtain ⟨L,M,h⟩ := r'
      refine ⟨L,M,fun m hm i₀ j₀ Λ v s₀ hs => ?_⟩
      obtain ⟨s,h₁,h₂,⟨c,old⟩,new⟩ := h m hm i₀ j₀ Λ v s₀ hs
      refine ⟨s,h₁,h₂,c,fun p hp => ?_⟩
      rw [List.zip_cons_cons] at hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact new
      · exact old p hp

theorem return_window (sigma : Subst n) {beta : ℝ} {ell : Fin n → ℝ}
    (lengths : sigma.LengthVec beta ell) (expands : 1 < beta)
    {F : Type*} [NormedAddCommGroup F]
    (H : (Fin n → ℤ) →+ F) (δ : ℝ)
    (decay : ∀ N : Fin n → ℤ, ∃ M, ∀ m, M ≤ m → ‖H ((sigma.mat^m) *ᵥ N)‖ ≤ δ)
    
    {T : Finset (Overlap n)} (trap : sigma.IsTrapSet beta ell T)
    (noSeam : ∀ a ∈ T, a.2.2 ≠ 0)
    (o : Overlap n) (ho : o ∈ T) (real : sigma.RealOverlap beta ell o) :
    ∃ (d : ℕ) (root : Fin n) (N : Fin n → ℤ), ∀ (X : ℝ) (D₀ : ℕ), ∃ (m : ℕ) (t₁ t₂ : ℝ), D₀ ≤ m ∧ 0 ≤ t₁ ∧ 0 ≤ t₂ ∧
      t₁+X ≤ len ell (sigma.iter (d+m) root) ∧ t₂+X ≤ len ell (sigma.iter (d+m) root) ∧
      ‖H ((sigma.mat^m) *ᵥ N)‖ ≤ δ ∧ observedLength ell ((sigma.mat^m) *ᵥ N) = t₁-t₂ ∧
      ∀ i j, i < (sigma.iter (d+m) root).length → j < (sigma.iter (d+m) root).length →
        t₁ ≤ pos ell (sigma.iter (d+m) root) i → pos ell (sigma.iter (d+m) root) i ≤ t₁+X →
        t₂ ≤ pos ell (sigma.iter (d+m) root) j → pos ell (sigma.iter (d+m) root) j ≤ t₂+X →
        cut (sigma.iter (d+m) root) i ≠ cut (sigma.iter (d+m) root) j + (sigma.mat^m) *ᵥ N := by
  classical
  have hb := zero_lt_one.trans expands
  obtain ⟨a₀,_,least⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin n)) ell
    ⟨o.1,Finset.mem_univ _⟩
  let μ := ell a₀
  have μpos : 0 < μ := lengths.1 _
  obtain ⟨d,root,N,rows⟩ := native_row sigma lengths hb o (trap.overlap o ho) real
  refine ⟨d,root,N,fun X D₀ => ?_⟩
  obtain ⟨L₀,hL₀⟩ := exists_nat_gt (X/μ)
  obtain ⟨M₁,cover⟩ := deep_row_covers sigma lengths expands o (trap.overlap o ho) (L₀+1)
  obtain ⟨M₂,tiny⟩ := decay N
  let m := max (max M₁ M₂) (max D₀ 0)
  obtain ⟨r,t,same,anchor,pairs,i₀,i₁,j₀,j₁,ordered,labels,mem⟩ := rows m
  let W := sigma.iter (d+m) root
  let z := pos ell W t.val - pos ell W r.val
  have state (x : Pair W W) (hx : x ∈ pairs) : OrderedSourceRefinement.read ell z x ∈ T := by
    have inside (l : ℕ) : ∀ c ∈ wordIter (sigma.trapSub beta ell) l o, c ∈ T := by
      induction l with
      | zero => intro c hc; simp only [wordIter, List.mem_singleton] at hc; exact hc ▸ ho
      | succ l ih =>
        intro c hc
        obtain ⟨b,hb',hc⟩ := List.mem_flatMap.mp hc
        exact trap.closed b (ih b hb') c (sigma.trapSub_mem lengths hb (trap.overlap b (ih b hb')) hc)
    apply inside m
    rw [← labels]
    exact List.mem_map.mpr ⟨x,hx,rfl⟩
  obtain ⟨i,fits,covered⟩ := cover m (by omega) W z pairs ordered labels i₀ i₁ j₀ j₁ mem
  obtain ⟨p,hp,pi⟩ := covered i le_rfl (by omega)
  obtain ⟨q,hq,qi⟩ := covered (i+(L₀+1)) (by omega) le_rfl
  obtain ⟨p0,p1,p2,p3,po⟩ := (mem p).mp hp
  obtain ⟨q0,q1,q2,q3,qo⟩ := (mem q).mp hq
  let x₀ := pos ell W (i+1)
  have iW : i+(L₀+1) < W.length := by rw [← qi]; exact q.1.isLt
  have pyx : z + pos ell W p.2.val < x₀ := by
    have h := po.1
    simp only [OrderedSourceRefinement.read, List.get_eq_getElem] at h
    have sp := pos_succ ell W p.1.val p.1.isLt
    simp only [pi] at h sp
    change _ < pos ell W (i+1)
    rw [sp]; linarith
  have qyx : pos ell W (i+(L₀+1)) < z + pos ell W (q.2.val+1) := by
    have h := qo.2
    simp only [OrderedSourceRefinement.read, List.get_eq_getElem] at h
    have sq := pos_succ ell W q.2.val q.2.isLt
    rw [sq]
    simp only [qi] at h
    linarith
  have long : x₀ + X < pos ell W (i+(L₀+1)) := by
    have gain (j : ℕ) (h : i+1+j ≤ W.length) : pos ell W (i+1) + j*μ ≤ pos ell W (i+1+j) := by
      induction j with
      | zero => simp
      | succ j ih =>
        have hj : i+1+j < W.length := by omega
        have f : μ ≤ ell W[i+1+j] := least _ (Finset.mem_univ _)
        rw [← add_assoc, pos_succ ell W _ hj]
        push_cast
        linarith [ih hj.le]
    have := gain L₀ (by omega)
    have e : i+1+L₀ = i+(L₀+1) := by omega
    rw [e] at this
    have := (div_lt_iff₀ μpos).mp hL₀
    change pos ell W (i+1) + X < _
    linarith
  have Wlen : len ell W = pos ell W W.length := (pos_length ell W).symm
  have endX := pos_mono ell lengths.1 W iW.le
  have endY := pos_mono ell lengths.1 W (Nat.succ_le_of_lt q.2.isLt)
  rw [Nat.succ_eq_add_one] at endY
  let A := cut W t.val - cut W r.val
  have zA : z = observedLength ell A := by simp only [z, A, length_sub, pos_cut]
  have anchor' : A = (sigma.mat^m) *ᵥ N := anchor
  refine ⟨m,x₀,x₀-z,by omega,pos_nonneg ell lengths.1 W _,
    by have := pos_nonneg ell lengths.1 W p.2.val; linarith,
    by change _ ≤ len ell W; rw [Wlen]; linarith,
    by change _ ≤ len ell W; rw [Wlen]; linarith,
    tiny m (by omega),by rw [← anchor', ← zA]; ring,?_⟩
  intro i' j' iL jL ilo ihi jlo jhi e
  change i' < W.length at iL
  change j' < W.length at jL
  change x₀ ≤ pos ell W i' at ilo
  change pos ell W i' ≤ x₀+X at ihi
  change x₀-z ≤ pos ell W j' at jlo
  change pos ell W j' ≤ x₀-z+X at jhi
  rw [← anchor'] at e
  change cut W i' = cut W j' + A at e
  have touch : z + pos ell W j' - pos ell W i' = 0 := by
    have := congrArg (observedLength ell) e
    rw [length_add, ← pos_cut, ← pos_cut, ← zA] at this
    linarith
  let c : Pair W W := (⟨i',iL⟩,⟨j',jL⟩)
  have flat : (OrderedSourceRefinement.read ell z c).2.2 = 0 := touch
  have lo₁ : i₀ ≤ i' := by
    by_contra! h
    have st := pos_strictMono ell lengths.1 W (show i' < i+1 by omega) (by omega)
    change pos ell W i' < x₀ at st
    linarith
  have hi₁ : i' < i₁ := by
    by_contra! h
    have st := pos_strictMono ell lengths.1 W (show q.1.val < i' by omega) iL.le
    rw [qi] at st
    linarith
  have lo₂ : j₀ ≤ j' := by
    by_contra! h
    have := pos_mono ell lengths.1 W (show j' ≤ p.2.val by omega)
    linarith
  have hi₂ : j' < j₁ := by
    by_contra! h
    have := pos_mono ell lengths.1 W (show q.2.val+1 ≤ j' by omega)
    linarith
  have inRow : c ∈ pairs := (mem c).mpr ⟨lo₁,hi₁,lo₂,hi₂,by
    constructor
    · change (OrderedSourceRefinement.read ell z c).2.2 < _
      rw [flat]; exact lengths.1 _
    · change _ < (OrderedSourceRefinement.read ell z c).2.2
      rw [flat]; exact neg_neg_of_pos (lengths.1 _)⟩
  exact noSeam _ (state c inRow) flat

/-- The letter slice itself is recurrent: it is the retained set `B` of matched
indices whose prefix counts of the group differ by the anchor's count. -/
theorem letter_slice (sigma : Subst n) {beta : ℝ} {ell : Fin n → ℝ}
    (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (primitive : sigma.mat.IsPrimitive)
    (lengths : sigma.LengthVec beta ell)
    (d : ℕ) (root : Fin n) (N : Fin n → ℤ) (q : Fin n → ℤ) (hq : ∀ a, q a = 0 ∨ q a = 1) :
    ∃ L M, ∀ m, M ≤ m → ∀ i₀ j₀ Λ, Valid sigma d root N m i₀ j₀ Λ → ∀ s₀, s₀+L ≤ Λ →
      ∃ s, s₀ ≤ s ∧ s ≤ s₀+L ∧ ∑ x, q x * (cut (sigma.iter (d+m) root) (j₀+s) +
        (sigma.mat^m) *ᵥ N - cut (sigma.iter (d+m) root) (i₀+s)) x = 0 := by
  classical
  have expands := pisot.2.1
  have hb := zero_lt_one.trans expands
  obtain ⟨I,fI,H,θ,θ0,θ1,shrink,split⟩ := full_split sigma root pisot irreducible lengths
  obtain ⟨⟨B,B0,hB⟩,decay⟩ := contraction_data sigma H θ θ0 θ1 shrink
  obtain ⟨ρ,mem⟩ := sigma.iter_mem_of_isPrimitive primitive
  obtain ⟨lam,W₁,φ₁,W₁0,hφ₁,split₁⟩ := split 1
  obtain ⟨c,W₂,φ₂,W₂0,hφ₂,split₂⟩ := split q
  have cutB (m r i) : ‖H (cut (sigma.iter m r) i)‖ ≤ B := by
    have h := hB 0 m r i
    simpa using h
  let roof := ∑ a : Fin n, ell a
  have cap (a : Fin n) : ell a ≤ roof :=
    Finset.single_le_sum (fun b _ => (lengths.1 b).le) (Finset.mem_univ a)
  have roof0 : 0 < roof := (lengths.1 root).trans_le (cap _)
  have lenUp (W : List (Fin n)) : len ell W ≤ W.length * roof := by
    unfold len
    induction W with
    | nil => simp
    | cons x W ih =>
      rw [List.map_cons, List.sum_cons, List.length_cons]
      push_cast
      linarith [cap x]
  have lam0 : 0 < lam := by
    by_contra! le
    obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt ((W₁*B+1)*roof/ell root) expands
    have s := split₁ (cut (sigma.iter m root) (sigma.iter m root).length)
    have e := sigma.len_iter lengths m root
    rw [total_cut _ _ le_rfl, ← pos_cut, pos_length] at s
    unfold len at e
    rw [e] at s
    have a := (abs_le.mp ((hφ₁ (cut (sigma.iter m root) (sigma.iter m root).length)).trans
      (mul_le_mul_of_nonneg_left (cutB m root _) W₁0))).2
    have up := lenUp (sigma.iter m root)
    rw [sigma.len_iter lengths m root] at up
    have := (div_lt_iff₀ (lengths.1 root)).mp hm
    have neg : lam * (beta^m*ell root) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg le (mul_nonneg (pow_nonneg hb.le _) (lengths.1 _).le)
    push_cast at s
    nlinarith
  obtain ⟨ψ,Wc,L,Mq,Wc0,ψle,onZero,ends⟩ := slice_data sigma (ell := ell) H θ B θ0 θ1 B0 hB ρ
    (fun a b => mem b a) root lam W₁ φ₁ lam0 W₁0 hφ₁ split₁ q c W₂ φ₂ W₂0 hφ₂ split₂
  obtain ⟨Ma,small⟩ := decay (1/(4*(Wc+1))) (by positivity) N
  refine ⟨L,max Mq Ma,fun m hm i₀ j₀ Λ valid s₀ hs₀ => ?_⟩
  obtain ⟨level,iΛ,jΛ⟩ := valid
  obtain ⟨W,hW⟩ : ∃ W, sigma.iter (d+m) root = W := ⟨_,rfl⟩
  obtain ⟨A,hA⟩ : ∃ A, (sigma.mat^m) *ᵥ N = A := ⟨_,rfl⟩
  have As := small m (by omega)
  rw [hA] at level As
  rw [hW] at iΛ jΛ
  rw [hW, hA]
  have Aψ : |ψ A| ≤ 1/4 := by
    refine (ψle A).trans ((mul_le_mul_of_nonneg_left As Wc0).trans ?_)
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  let E (s : ℕ) : Fin n → ℤ := cut W (j₀+s) + A - cut W (i₀+s)
  have total (s : ℕ) (hs : s ≤ Λ) : ∑ x, (1 : Fin n → ℤ) x * E s x = 0 := by
    simp only [E]
    rw [row_sub, row_add, total_cut W _ (by omega), total_cut W _ (by omega)]
    push_cast
    omega
  have value (s : ℕ) (hs : s ≤ Λ) : ((∑ x, q x * E s x : ℤ) : ℝ) =
      ψ (cut W (j₀+s)) + ψ A - ψ (cut W (i₀+s)) := by
    rw [onZero _ (total s hs)]
    simp only [E, map_sub, map_add]
  obtain ⟨⟨x,xlo,xhi,xtop⟩,⟨y,ylo,yhi,ytop⟩⟩ := ends (d+m) (by omega) root (i₀+s₀)
    (by rw [hW]; omega)
  rw [hW] at xtop ytop
  obtain ⟨sx,rfl⟩ := Nat.exists_eq_add_of_le xlo
  obtain ⟨sy,rfl⟩ := Nat.exists_eq_add_of_le ylo
  obtain ⟨s,hs,zero⟩ := passes_zero (fun d => ∑ x, q x * E (s₀+d) x) L (by
      intro d hd
      have jl' : j₀+(s₀+d) < W.length := by omega
      have il' : i₀+(s₀+d) < W.length := by omega
      have e : E (s₀+(d+1)) = E (s₀+d) +
          (Pi.single W[j₀+(s₀+d)] 1 - Pi.single W[i₀+(s₀+d)] 1) := by
        simp only [E]
        rw [← add_assoc s₀ d 1, ← add_assoc j₀, ← add_assoc i₀ (s₀+d) 1,
          cut_succ W _ jl', cut_succ W _ il']
        abel
      rw [e, row_add, add_sub_cancel_left, row_sub, row_single, row_single, abs_le]
      rcases hq W[j₀+(s₀+d)] with h | h <;> rcases hq W[i₀+(s₀+d)] with h' | h' <;>
        rw [h, h'] <;> norm_num) sx sy (by omega) (by omega) (by
      have v := value (s₀+sx) (by omega)
      have h := xtop (j₀+(s₀+sx))
      rw [add_assoc] at h
      have : ((∑ x, q x * E (s₀+sx) x : ℤ) : ℝ) < 1 := by linarith [(abs_le.mp Aψ).2]
      have : ∑ x, q x * E (s₀+sx) x < 1 := by exact_mod_cast this
      omega) (by
      have v := value (s₀+sy) (by omega)
      have h := ytop (j₀+(s₀+sy))
      rw [add_assoc] at h
      have : (-1:ℝ) < ((∑ x, q x * E (s₀+sy) x : ℤ) : ℝ) := by linarith [(abs_le.mp Aψ).1]
      have : (-1:ℤ) < ∑ x, q x * E (s₀+sy) x := by exact_mod_cast this
      omega)
  exact ⟨s₀+s,by omega,by omega,zero⟩

/-! ### Exact relation between fine and ancestor differences -/

/-- A cut is its inflated ancestor cut plus the literal prefix digit. -/
theorem cut_parent (sigma : Subst n) (k : ℕ) (V : List (Fin n)) (i : ℕ)
    (h : i < (V.flatMap (sigma.iter k)).length) :
    ∃ hp : par sigma k V i < V.length,
      cut (V.flatMap (sigma.iter k)) i = (sigma.mat^k) *ᵥ cut V (par sigma k V i) +
        cut (sigma.iter k V[par sigma k V i]) (i - st sigma k V (par sigma k V i)) := by
  obtain ⟨hp,lo,hi⟩ := par_spec sigma k V i h
  refine ⟨hp,?_⟩
  rw [st_step sigma k V _ hp] at hi
  have t := takeAt sigma k V _ hp (i - st sigma k V (par sigma k V i)) (by omega)
  rw [Nat.add_sub_cancel' lo] at t
  unfold cut
  rw [t, ab_append, ab_flatMap_iter]

/-- `E_fine = M^k P + (digit of the second arm - digit of the first arm)`. The
anchor enters through its refinement `u`. -/
theorem fine_parent (sigma : Subst n) (k : ℕ) (V : List (Fin n)) (u : Fin n → ℤ) (i j : ℕ)
    (hi : i < (V.flatMap (sigma.iter k)).length) (hj : j < (V.flatMap (sigma.iter k)).length) :
    ∃ (pi : par sigma k V i < V.length) (pj : par sigma k V j < V.length),
      cut (V.flatMap (sigma.iter k)) j + (sigma.mat^k) *ᵥ u - cut (V.flatMap (sigma.iter k)) i =
        (sigma.mat^k) *ᵥ (cut V (par sigma k V j) + u - cut V (par sigma k V i)) +
        (cut (sigma.iter k V[par sigma k V j]) (j - st sigma k V (par sigma k V j)) -
          cut (sigma.iter k V[par sigma k V i]) (i - st sigma k V (par sigma k V i))) := by
  obtain ⟨pi,ei⟩ := cut_parent sigma k V i hi
  obtain ⟨pj,ej⟩ := cut_parent sigma k V j hj
  refine ⟨pi,pj,?_⟩
  rw [ei, ej, Matrix.mulVec_sub, Matrix.mulVec_add]
  abel

/-- On matched cuts the total of `M^k P` is the difference of the two phases;
`P` itself need not have total zero. -/
theorem phase_total (sigma : Subst n) (k : ℕ) (V : List (Fin n)) (u : Fin n → ℤ) (i j : ℕ)
    (hi : i < (V.flatMap (sigma.iter k)).length) (hj : j < (V.flatMap (sigma.iter k)).length)
    (level : (j : ℤ) = i - ∑ x, (1 : Fin n → ℤ) x * ((sigma.mat^k) *ᵥ u) x) :
    ∑ x, (1 : Fin n → ℤ) x *
        ((sigma.mat^k) *ᵥ (cut V (par sigma k V j) + u - cut V (par sigma k V i))) x =
      ((i:ℤ) - st sigma k V (par sigma k V i)) - ((j:ℤ) - st sigma k V (par sigma k V j)) := by
  have start (p : ℕ) (hp : p ≤ V.length) :
      ∑ a, (1 : Fin n → ℤ) a * ((sigma.mat^k) *ᵥ cut V p) a = st sigma k V p := by
    rw [← cut_st]
    apply total_cut
    rw [← st_whole]
    exact st_mono sigma k V hp
  rw [Matrix.mulVec_sub, Matrix.mulVec_add, row_sub, row_add,
    start _ (par_spec sigma k V j hj).1.le, start _ (par_spec sigma k V i hi).1.le]
  omega

/-- Phase gap. For bounded ancestor differences the two phases at a deep level
differ by a fixed fraction of the supertile size, unless `P = 0`. -/
theorem phase_gap (sigma : Subst n) {beta : ℝ} {ell : Fin n → ℝ} (letter : Fin n)
    (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (irreducible : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec beta ell) :
    ∃ (I : Type) (_ : Fintype I) (H : (Fin n → ℤ) →+ (I → ℂ)),
      (∃ B, ∀ m r i, ‖H (cut (sigma.iter m r) i)‖ ≤ B) ∧
      (∀ δ, 0 < δ → ∀ N : Fin n → ℤ, ∃ M, ∀ m, M ≤ m → ‖H ((sigma.mat^m) *ᵥ N)‖ ≤ δ) ∧
      ∀ R : ℝ, ∃ c, 0 < c ∧ ∃ k₀, ∀ k, k₀ ≤ k → ∀ P : Fin n → ℤ, P ≠ 0 → ‖H P‖ ≤ R →
        c * beta^k ≤ |((∑ x, (1 : Fin n → ℤ) x * ((sigma.mat^k) *ᵥ P) x : ℤ) : ℝ)| := by
  classical
  have expands := pisot.2.1
  have hb := zero_lt_one.trans expands
  obtain ⟨I,fI,H,θ,θ0,θ1,shrink,split⟩ := full_split sigma letter pisot irreducible lengths
  obtain ⟨⟨B,B0,hB⟩,decay⟩ := contraction_data sigma H θ θ0 θ1 shrink
  obtain ⟨_,_,H',_,g,_,_,g0,_,gap⟩ := norm_gap sigma letter pisot irreducible lengths
  have cutB (m r i) : ‖H (cut (sigma.iter m r) i)‖ ≤ B := by
    have h := hB 0 m r i
    simpa using h
  refine ⟨I,fI,H,⟨B,cutB⟩,decay,fun R => ?_⟩
  have ellNe (P : Fin n → ℤ) (hP : P ≠ 0) : observedLength ell P ≠ 0 := by
    intro z
    have h := gap 0 P hP ⟨P,by simp⟩
    rw [z, abs_zero, zero_mul, pow_zero, mul_one] at h
    linarith
  choose cq Wq φq Wq0 hφq splitq using split
  let lam := cq 1
  have lenPow (k : ℕ) (E) : observedLength ell ((sigma.mat^k) *ᵥ E) = beta^k * observedLength ell E := by
    have one (D : Fin n → ℤ) : observedLength ell (sigma.mat *ᵥ D) = beta * observedLength ell D := by
      simp only [observedLength, Matrix.mulVec, dotProduct]
      push_cast
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      have := lengths.2 b
      calc
        _ = (∑ a, ell a * (sigma.mat a b : ℝ)) * D b := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => by ring
        _ = _ := by rw [← this]; ring
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', ← Matrix.mulVec_mulVec, one, ih, pow_succ']; ring
  have lamNe : lam ≠ 0 := by
    intro z
    obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt ((Wq 1*B+1)*(∑ a, ell a)/ell letter) expands
    have s := splitq 1 (cut (sigma.iter m letter) (sigma.iter m letter).length)
    rw [total_cut _ _ le_rfl, show cq 1 = 0 from z, zero_mul, zero_add] at s
    have a := (abs_le.mp ((hφq 1 (cut (sigma.iter m letter) (sigma.iter m letter).length)).trans
      (mul_le_mul_of_nonneg_left (cutB m letter _) (Wq0 1)))).2
    have up : len ell (sigma.iter m letter) ≤ (sigma.iter m letter).length * ∑ a, ell a := by
      generalize sigma.iter m letter = W
      unfold len
      induction W with
      | nil => simp
      | cons x W ih =>
        rw [List.map_cons, List.sum_cons, List.length_cons]
        have := Finset.single_le_sum (f := ell) (fun b _ => (lengths.1 b).le) (Finset.mem_univ x)
        push_cast
        linarith
    rw [sigma.len_iter lengths m letter] at up
    have := (div_lt_iff₀ (lengths.1 letter)).mp hm
    have roof0 : 0 < ∑ a, ell a := (lengths.1 letter).trans_le
      (Finset.single_le_sum (f := ell) (fun b _ => (lengths.1 b).le) (Finset.mem_univ letter))
    push_cast at s
    nlinarith
  -- bounded differences of small length are finite in number
  let bound (a : Fin n) : ℤ := ⌈|cq (Pi.single a 1)| + Wq (Pi.single a 1) * |R|⌉
  have fin : {P : Fin n → ℤ | P ≠ 0 ∧ ‖H P‖ ≤ R ∧ |observedLength ell P| ≤ 1}.Finite := by
    refine (Set.finite_Icc (fun a => -bound a) bound).subset ?_
    rintro P ⟨_,hR,h1⟩
    have each (a : Fin n) : |P a| ≤ bound a := by
      have s := splitq (Pi.single a 1) P
      have e : ∑ x, (Pi.single a (1:ℤ) : Fin n → ℤ) x * P x = P a := by simp [Pi.single_apply]
      rw [e] at s
      have h : |(P a : ℝ)| ≤ |cq (Pi.single a 1)| + Wq (Pi.single a 1) * |R| := by
        rw [s]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) h1
        · exact (hφq _ P).trans (mul_le_mul_of_nonneg_left (hR.trans (le_abs_self R)) (Wq0 _))
      have := h.trans (Int.le_ceil _)
      exact_mod_cast this
    exact ⟨fun a => (abs_le.mp (each a)).1,fun a => (abs_le.mp (each a)).2⟩
  obtain ⟨η,η0,hη⟩ : ∃ η : ℝ, 0 < η ∧ ∀ P : Fin n → ℤ, P ≠ 0 → ‖H P‖ ≤ R →
      η ≤ |observedLength ell P| := by
    by_cases ne : fin.toFinset.Nonempty
    · obtain ⟨P₀,h₀,least⟩ := Finset.exists_min_image fin.toFinset
        (fun P => |observedLength ell P|) ne
      have p₀ := (fin.mem_toFinset.mp h₀)
      refine ⟨min 1 |observedLength ell P₀|,lt_min one_pos (abs_pos.mpr (ellNe P₀ p₀.1)),
        fun P hP hR => ?_⟩
      by_cases h : |observedLength ell P| ≤ 1
      · exact (min_le_right _ _).trans (least P (fin.mem_toFinset.mpr ⟨hP,hR,h⟩))
      · exact (min_le_left _ _).trans (not_le.mp h).le
    · refine ⟨1,one_pos,fun P hP hR => ?_⟩
      by_contra! h
      exact ne ⟨P,fin.mem_toFinset.mpr ⟨hP,hR,h.le⟩⟩
  have la : 0 < |lam| := abs_pos.mpr lamNe
  obtain ⟨k₀,hk₀⟩ := pow_unbounded_of_one_lt (2*(Wq 1*|R|)/(|lam| * η)) expands
  refine ⟨|lam| * η/2,by positivity,k₀,fun k hk P hP hR => ?_⟩
  have big := hk₀.trans_le (pow_le_pow_right₀ expands.le hk)
  rw [div_lt_iff₀ (mul_pos la η0)] at big
  have powH : ‖H ((sigma.mat^k) *ᵥ P)‖ ≤ |R| := by
    have step (s : ℕ) : ‖H ((sigma.mat^s) *ᵥ P)‖ ≤ ‖H P‖ := by
      induction s with
      | zero => simp
      | succ s ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec]
        refine (shrink _).trans (le_trans ?_ ih)
        exact mul_le_of_le_one_left (norm_nonneg _) θ1.le
    exact (step k).trans (hR.trans (le_abs_self R))
  rw [splitq, lenPow]
  have main : |lam| * η*beta^k ≤ |cq 1 * (beta^k * observedLength ell P)| := by
    rw [abs_mul, abs_mul, abs_of_pos (pow_pos hb k)]
    have := mul_le_mul_of_nonneg_left (hη P hP hR) (mul_pos la (pow_pos hb k)).le
    calc
      _ = |lam| * beta^k*η := by ring
      _ ≤ |lam| * beta^k*|observedLength ell P| := this
      _ = _ := by ring
  have err := (hφq 1 ((sigma.mat^k) *ᵥ P)).trans (mul_le_mul_of_nonneg_left powH (Wq0 1))
  have tri := abs_sub_abs_le_abs_sub (cq 1 * (beta^k * observedLength ell P))
    (-(φq 1 ((sigma.mat^k) *ᵥ P)))
  rw [sub_neg_eq_add, abs_neg] at tri
  linarith

/-- The honest scalar test. If the two arms have equal phase inside their
depth `k` ancestors and the phase gap applies, the ancestor cuts are one
common cut of the same placed pair, at most one block to the left. -/
theorem equal_phase_is_common_cut (sigma : Subst n) (k : ℕ) (V : List (Fin n)) (u : Fin n → ℤ)
    (i j : ℕ) (hi : i < (V.flatMap (sigma.iter k)).length)
    (hj : j < (V.flatMap (sigma.iter k)).length)
    (level : (j : ℤ) = i - ∑ x, (1 : Fin n → ℤ) x * ((sigma.mat^k) *ᵥ u) x)
    (gap : cut V (par sigma k V j) + u - cut V (par sigma k V i) ≠ 0 →
      ∑ x, (1 : Fin n → ℤ) x *
        ((sigma.mat^k) *ᵥ (cut V (par sigma k V j) + u - cut V (par sigma k V i))) x ≠ 0)
    (phase : i - st sigma k V (par sigma k V i) = j - st sigma k V (par sigma k V j)) :
    ∃ i' j', i' ≤ i ∧ j' ≤ j ∧ i-i' = j-j' ∧
      (∃ a, i-i' < (sigma.iter k a).length) ∧
      cut (V.flatMap (sigma.iter k)) j' + (sigma.mat^k) *ᵥ u = cut (V.flatMap (sigma.iter k)) i' := by
  obtain ⟨pi,loi,hii⟩ := par_spec sigma k V i hi
  obtain ⟨pj,loj,_⟩ := par_spec sigma k V j hj
  have zero : cut V (par sigma k V j) + u - cut V (par sigma k V i) = 0 := by
    by_contra ne
    apply gap ne
    rw [phase_total sigma k V u i j hi hj level]
    omega
  refine ⟨st sigma k V (par sigma k V i),st sigma k V (par sigma k V j),loi,loj,phase,
    ⟨V[par sigma k V i],?_⟩,?_⟩
  · rw [st_step sigma k V _ pi] at hii
    omega
  · rw [cut_st, cut_st, ← Matrix.mulVec_add, sub_eq_zero.mp zero]

end PisotSpec.RareJointZero
