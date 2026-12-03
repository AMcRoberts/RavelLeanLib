import Foundations.Substitutions.Dynamics.ParikhReturnLattice

/-!
# The torsion channel of a genuinely Pisot substitution is nilpotent

`IsPisotPoly` (the class of `HasRealTrap`) allows `χ_M = P · X^k`. There `M` is singular, so the
boundary argument of `bdry_eq_zero` stops one step early, and that step is the whole content:

* `bdry_nilpotent`: edge-consistent boundary data has its boundary vector killed by `Mⁱ` for some
  `i` (it lies in the left generalized `0`-eigenspace). For `det M ≠ 0` this is `bdry_eq_zero`.
* `returnSum_potential`: a letter weight silent on every return word is a coboundary
  `φ a = h b − h a` on legal pairs (prefix sums along one deep supertile).
* `returnSum_nilpotent`: a complex letter weight silent on every return word satisfies
  `φ Mⁱ = 0` for some `i`.

So the charges that could carry a Parikh-coset (torsion/flat) obstruction live in the nilpotent
part of `M` and are annihilated after finitely many substitution steps — the same transient
behaviour as the alias channel (`lam_zero_imp_nilpotent`).
-/

open Polynomial Matrix

namespace PisotSpec

namespace Subst

variable {n : ℕ} (σ : Subst n)

/-- **Boundary vectors are nilpotent** for a Pisot characteristic polynomial. -/
theorem bdry_nilpotent {β : ℝ} (hP : IsPisotPoly σ.mat.charpoly β) (hne : ∀ a, σ.img a ≠ [])
    (hocc : ∀ a, ∃ k c, a ∈ σ.iter k c) (P N : Fin n → ℂ)
    (hPN : ∀ a b, σ.Legal2 a b → N a = P b) :
    ∃ i, bdry P N ᵥ* σ.mat.map (Int.castRingHom ℂ) ^ i = 0 := by
  classical
  set MC := σ.mat.map (Int.castRingHom ℂ)
  have hmem : ∀ m : ℕ, (fun m => (σ.firstL^[m], σ.lastL^[m])) m ∈ (Set.univ :
      Set ((Fin n → Fin n) × (Fin n → Fin n))) := fun _ => trivial
  obtain ⟨i, j, hij, heq⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem hmem Set.finite_univ
  simp only [Prod.mk.injEq] at heq
  have hfix : (bdry P N ᵥ* MC ^ i) ᵥ* MC ^ (j - i) = bdry P N ᵥ* MC ^ i := by
    rw [Matrix.vecMul_vecMul, ← pow_add, Nat.add_sub_cancel' hij.le,
      σ.bdry_vecMul_pow hne hocc P N hPN, σ.bdry_vecMul_pow hne hocc P N hPN, heq.1, heq.2]
  exact ⟨i, σ.vecMul_pow_fixed_zero hP _ (by omega) hfix⟩

/-- A letter weight silent on every return word is a coboundary on legal pairs. -/
theorem returnSum_potential (hne : ∀ a, σ.img a ≠ []) {p : ℕ} (hp : ∀ a b, a ∈ σ.iter p b)
    {G : Type*} [AddCommGroup G] (φ : Fin n → G)
    (hret : ∀ k c i j (hi : i < (σ.iter k c).length) (hj : j < (σ.iter k c).length),
      (σ.iter k c)[i] = (σ.iter k c)[j] → psum φ (σ.iter k c) i = psum φ (σ.iter k c) j)
    (c : Fin n) : ∃ h : Fin n → G, ∀ a b, σ.Legal2 a b → h a + φ a = h b := by
  classical
  have hdeep : ∀ q : Fin n × Fin n, ∃ K, σ.Legal2 q.1 q.2 → ∀ m, K ≤ m → ∀ c,
      [q.1, q.2] <:+: σ.iter m c := by
    intro q
    by_cases hq : σ.Legal2 q.1 q.2
    · obtain ⟨k, c, hk⟩ := hq
      obtain ⟨K, hK⟩ := σ.legal_infix_deep hne hp (w := [q.1, q.2]) ⟨k, c, hk⟩
      exact ⟨K, fun _ => hK⟩
    · exact ⟨0, fun h => absurd h hq⟩
  choose Kq hKq using hdeep
  let K := Finset.univ.sup Kq + p
  have hKle : ∀ q, Kq q ≤ K := fun q =>
    (Finset.le_sup (f := Kq) (Finset.mem_univ q)).trans (Nat.le_add_right _ _)
  set U := σ.iter K c with hU
  have hmem : ∀ a, a ∈ U := fun a => σ.mem_iter_ge hne hp (by omega) a c
  let fi : Fin n → ℕ := fun a => U.idxOf a
  have hfi : ∀ a, fi a < U.length := fun a => List.idxOf_lt_length_of_mem (hmem a)
  have hfiget : ∀ a, U[fi a]'(hfi a) = a := fun a => List.getElem_idxOf (hfi a)
  let h : Fin n → G := fun a => psum φ U (fi a)
  have hlet : ∀ i (hi : i < U.length), psum φ U i = h U[i] := by
    intro i hi
    exact hret K c i (fi U[i]) hi (hfi _) (hfiget _).symm
  refine ⟨h, fun a b hab => ?_⟩
  obtain ⟨s, t, hst⟩ := hKq (a, b) hab K (hKle _) c
  have hl : (s ++ [a, b] ++ t).length = U.length := by rw [hst]
  simp only [List.length_append, List.length_cons, List.length_nil] at hl
  have ga : U[s.length]'(by omega) = a := by
    simp only [hU, ← hst]; simp
  have gb : U[s.length + 1]'(by omega) = b := by
    simp only [hU, ← hst]
    rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
    simp
  have e1 := hlet s.length (by omega)
  have e2 := hlet (s.length + 1) (by omega)
  rw [psum_succ φ U s.length (by omega), e1, ga] at e2
  rw [gb] at e2
  exact e2

/-- **Silent charges are nilpotent.** For a Pisot characteristic polynomial (nilpotent factor
allowed) and a primitive substitution, a complex letter weight whose sum over every return word
vanishes is killed by a power of `M` (acting on the left). -/
theorem returnSum_nilpotent {β : ℝ} (hP : IsPisotPoly σ.mat.charpoly β) (hne : ∀ a, σ.img a ≠ [])
    {p : ℕ} (hp : ∀ a b, a ∈ σ.iter p b) (φ : Fin n → ℂ)
    (hret : ∀ k c i j (hi : i < (σ.iter k c).length) (hj : j < (σ.iter k c).length),
      (σ.iter k c)[i] = (σ.iter k c)[j] → psum φ (σ.iter k c) i = psum φ (σ.iter k c) j) :
    ∃ i, φ ᵥ* σ.mat.map (Int.castRingHom ℂ) ^ i = 0 := by
  classical
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; exact ⟨0, funext fun a => a.elim0⟩
  obtain ⟨h, hh⟩ := σ.returnSum_potential hne hp φ hret ⟨0, hn⟩
  have hocc : ∀ a, ∃ k c, a ∈ σ.iter k c := fun a => ⟨p, a, hp a a⟩
  obtain ⟨i, hi⟩ := σ.bdry_nilpotent hP hne hocc h (fun a => h a + φ a) (fun a b hab => hh a b hab)
  refine ⟨i, ?_⟩
  have hb : bdry h (fun a => h a + φ a) = φ := by
    funext a; simp [bdry]
  rwa [hb] at hi

end Subst

end PisotSpec
