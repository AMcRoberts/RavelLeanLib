/- Ravel Project, various models
See docs/AbelianSurfaces.md. Scalar-two Taylor return, equations (1)–(4),
in the 11 December 2026 draft. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.Primary
import Foundations.NumberTheory.AbelianSurfaces.Scalar.Elimination

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar
open Matrix
noncomputable section
variable {R K : Type} [CommRing R] [Field K]
  {T J D H Q : Type} [Fintype T] [Fintype J] [DecidableEq J]

/-- C records the action of the tests on singleton generators. The
other rows read the horizontal equations on the transformed generators.
A coefficient vector is indexed by (test, generator). -/
def stack (C : D → T → R) (A : H → T × J → R) : (D × J) ⊕ H → T × J → R
  | .inl (d,j), (t,k) => if k=j then C d t else 0
  | .inr h, p => A h p

theorem stack_left (C : D → T → R) (A : H → T × J → R)
    (φ : R →+* K) (x : T × J → K) (d : D) (j : J) :
    readRow φ (stack C A (.inl (d,j))) x = ∑ t, φ (C d t) * x (t,j) := by
  simp [readRow,dotProduct,Fintype.sum_prod_type,stack,apply_ite φ,ite_mul]

theorem stack_base (C : D → T → R) (A : H → T × J → R)
    (x : T × J → R) (d : D) (j : J) :
    stack C A (.inl (d,j)) ⬝ᵥ x = ∑ t, C d t * x (t,j) := by
  simp [dotProduct,Fintype.sum_prod_type,stack,ite_mul]

section Point
variable {B V W : Type} [CommRing B] [Algebra K B] [IsArtinianRing B]
  [AddCommGroup V] [Module K V] [Module B V]
  [IsScalarTower K B V] [SMulCommClass B K V]
  [AddCommGroup W] [Module K W] [Module B W] [IsScalarTower K B W]

omit [DecidableEq J] [IsArtinianRing B] in
theorem evaluate_tensor (φ : R →+* K) (t : T → B) (g : J → V)
    (r : T × J → R) (l : V →ₗ[K] K)
    (compat : ∀ i j, φ (r (i,j)) = l (t i • g j))
    (a : T → K) (b : J → K) :
    readRow φ r (fun p => a p.1 * b p.2) =
      l ((∑ i, a i • t i) • (∑ j, b j • g j)) := by
  unfold readRow dotProduct
  rw [Fintype.sum_prod_type,Finset.sum_smul,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_assoc,Finset.smul_sum,map_smul,map_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Function.comp_apply,compat,smul_comm (t i) (b j),map_smul,smul_eq_mul]
  ring

/-- Passage from a generalized primary to a witness in the simultaneous
stacked kernel. The singleton action is killed on the entire module.
Only the horizontal rows have to vanish literally on v. -/
theorem fibre (φ : R →+* K)
    (C : D → T → R) (A : H → T × J → R) (q : Q → T × J → R)
    (t : T → B) (g : J → V) (s : D → W) (l : D → W →ₗ[K] K)
    (h : H → V →ₗ[K] K) (out : Q → V →ₗ[K] K)
    (ht : Submodule.span K (Set.range t) = ⊤)
    (hg : Submodule.span K (Set.range g) = ⊤)
    (cs : ∀ d i, φ (C d i) = l d (t i • s d))
    (ac : ∀ d i j, φ (A d (i,j)) = h d (t i • g j))
    (qc : ∀ d i j, φ (q d (i,j)) = out d (t i • g j))
    (I : Ideal B) (v : V)
    (exclude : ∀ w : W, (∀ b ∈ I, b • w = 0) → w = 0)
    (primary : ∃ N : ℕ, ∀ b ∈ I^N, b • v = 0)
    (horizontal : ∀ d, h d v = 0) (visible : ∃ d, out d v ≠ 0) :
    ∃ (x : T × J → K) (d : Q),
      (∀ r, readRow φ (stack C A r) x = 0) ∧ readRow φ (q d) x ≠ 0 := by
  obtain ⟨e,_,fix,kill⟩ := separate I exclude v primary
  obtain ⟨a,ea⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp
    (show e ∈ Submodule.span K (Set.range t) by rw [ht]; trivial)
  obtain ⟨b,eb⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp
    (show v ∈ Submodule.span K (Set.range g) by rw [hg]; trivial)
  obtain ⟨d,hit⟩ := visible
  refine ⟨fun p => a p.1 * b p.2,d,?_,?_⟩
  · rintro (⟨u,j⟩|z)
    · rw [stack_left]
      have zero : ∑ i, φ (C u i)*a i = 0 := by
        have eq := congrArg (l u) (kill (s u))
        rw [← ea,Finset.sum_smul,map_sum,map_zero] at eq
        simp only [smul_assoc,map_smul,smul_eq_mul] at eq
        simpa only [cs,mul_comm] using eq
      simp only [← mul_assoc,← Finset.sum_mul,zero,zero_mul]
    · change readRow φ (A z) _ = 0
      rw [evaluate_tensor φ t g _ (h z) (ac z),ea,eb,fix,horizontal]
  · rw [evaluate_tensor φ t g _ (out d) (qc d),ea,eb,fix]
    exact hit
end Point

variable [IsDomain R] [Fintype D] [Fintype H]

/-- The singleton coefficients vanish separately for each original
generator. No arrow on the formal fibre is evaluated at a generic point. -/
theorem global_class (C : D → T → R) (A : H → T × J → R) (q : Q → T × J → R)
    (points : ∀ d : R, d ≠ 0 → ∃ (φ : R →+* K) (x : T × J → K) (b : Q),
      φ d ≠ 0 ∧ (∀ a, readRow φ (stack C A a) x = 0) ∧ readRow φ (q b) x ≠ 0) :
    ∃ (y : T × J → R) (b : Q), (∀ d j, ∑ t, C d t * y (t,j) = 0) ∧
      (∀ h, A h ⬝ᵥ y = 0) ∧ q b ⬝ᵥ y ≠ 0 := by
  obtain ⟨y,b,hy,hb⟩ := lift_kernel _ _ points
  exact ⟨y,b,fun d j => (stack_base C A y d j).symm.trans (hy (.inl (d,j))),
    fun h => hy (.inr h),hb⟩


/-- Taylor specialization works for nonreduced coefficient rings. -/
theorem jet_class [IsNoetherianRing R]
    (C : D → T → R) (A : H → T × J → R) (q : Q → T × J → R)
    (points : ∀ d : R, d ≠ 0 → ∃ (φ : R →+* K) (x : T × J → K) (b : Q),
      φ d ≠ 0 ∧ (∀ a, readRow φ (stack C A a) x = 0) ∧ readRow φ (q b) x ≠ 0)
    (I : Ideal R) (proper : I ≠ ⊤) :
    ∃ (n : ℕ) (y : T × J → R) (b : Q),
      (∀ d j, ∑ t, C d t * y (t,j) = 0) ∧ (∀ h, A h ⬝ᵥ y = 0) ∧
      q b ⬝ᵥ y ∈ I ^ n ∧
      ∀ {U : Type} [CommRing U] (ψ : R →+* U), RingHom.ker ψ = I^(n+1) →
        (∀ d j, ∑ t, ψ (C d t) * ψ (y (t,j)) = 0) ∧
        (∀ h, readRow ψ (A h) (ψ ∘ y) = 0) ∧ readRow ψ (q b) (ψ ∘ y) ≠ 0 := by
  obtain ⟨y,b,zero,hz,hit⟩ := global_class C A q points
  obtain ⟨n,mem,miss⟩ := first_jet I proper hit
  refine ⟨n,y,b,zero,hz,mem,?_⟩
  intro U inst ψ ker
  have maprow (a : T × J → R) : readRow ψ a (ψ ∘ y) = ψ (a ⬝ᵥ y) := by
    simp [readRow,dotProduct]
  refine ⟨fun d j => ?_,fun h => ?_,?_⟩
  · simpa using congrArg ψ (zero d j)
  · rw [maprow,hz,map_zero]
  · rw [maprow]
    intro e
    exact miss (ker ▸ (show q b ⬝ᵥ y ∈ RingHom.ker ψ from e))

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar
