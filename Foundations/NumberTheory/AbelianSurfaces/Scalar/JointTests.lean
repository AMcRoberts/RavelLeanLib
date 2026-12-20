/- Ravel Project, various models
Modularity of abelian surfaces over Q, dmt:identify.
One list of words over every infinitesimal stage. The quotient, its
representatives and prime powers can change at every stage. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.PowerSamples
import Foundations.NumberTheory.AbelianSurfaces.Scalar.RankDetermination

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.TraceComparison
open Matrix
variable {R K G S I J : Type} [CommRing R] [Field K] [Group G]
    [Fintype I] [DecidableEq I] [Fintype J] {n : ℕ} [NeZero n]

omit [DecidableEq I] in
/-- Work on a finite quotient of the joint image. The quotient is
shared by the two actions, including the mixed local words. -/
theorem stage_tests {Q : Type} [Group Q] [DecidableEq Q]
    (ρ σ : Q →* Matrix (Fin n) (Fin n) R) (q : G →* Q)
    (a : I → G) (u : J → G) (f : S → Q) (ws : List (Witness S Q))
    (same : ∀ w ∈ ws, (ρ (f w.1)).charpoly = (σ (f w.1)).charpoly)
    (complete : (table f ws (q ∘ testWord a u)).isSome = true)
    (i : TestIndex I J) :
    (ρ (q (testWord a u i))).trace = (σ (q (testWord a u i))).trace := by
  obtain ⟨w,hw,e⟩ := (table_complete _ _ _).mp complete i
  change evaluate f w = q (testWord a u i) at e
  rw [← e]
  cases subsingleton_or_nontrivial R with
  | inl h => exact Subsingleton.elim _ _
  | inr h => exact sample_compare (NeZero.pos n) ρ σ f _ (same _ hw)

variable [IsLocalRing R] [IsNoetherianRing R]

omit [DecidableEq I] in
theorem jet_tests (D : Ideal R) (proper : D ≠ ⊤)
    (ρ σ : G →* Matrix (Fin n) (Fin n) R) (a : I → G) (u : J → G)
    (Q : ℕ → Type) [∀ k, Group (Q k)] [∀ k, DecidableEq (Q k)]
    (q : ∀ k, G →* Q k)
    (A B : ∀ k, Q k →* Matrix (Fin n) (Fin n) (R ⧸ D^k))
    (left : ∀ k g, A k (q k g) = (ρ g).map (Ideal.Quotient.mk (D^k)))
    (right : ∀ k g, B k (q k g) = (σ g).map (Ideal.Quotient.mk (D^k)))
    (f : ∀ k, S → Q k) (ws : ∀ k, List (Witness S (Q k)))
    (same : ∀ k, ∀ w ∈ ws k, (A k (f k w.1)).charpoly = (B k (f k w.1)).charpoly)
    (complete : ∀ k, (table (f k) (ws k) (q k ∘ testWord a u)).isSome = true)
    (i : TestIndex I J) :
    (ρ (testWord a u i)).trace = (σ (testWord a u i)).trace := by
  apply sub_eq_zero.mp
  apply jet_separates D proper
  intro k
  have e := stage_tests (A k) (B k) (q k) a u (f k) (ws k) (same k) (complete k) i
  rw [left,right] at e
  rw [map_sub,sub_eq_zero,AddMonoidHom.map_trace,AddMonoidHom.map_trace]
  exact e

omit [Fintype I] [DecidableEq I] [Fintype J] [NeZero n] [IsLocalRing R] [IsNoetherianRing R] in
theorem tests_map (φ : R →+* K) (ρ σ : G →* Matrix (Fin n) (Fin n) R)
    (a : I → G) (u : J → G)
    (tr : ∀ i, (ρ (testWord a u i)).trace = (σ (testWord a u i)).trace) :
    testsAgree (φ.mapMatrix.toMonoidHom.comp ρ) (φ.mapMatrix.toMonoidHom.comp σ) a u := by
  intro i
  have e := congrArg φ (tr i)
  rw [AddMonoidHom.map_trace,AddMonoidHom.map_trace] at e
  exact e

omit [Fintype J] in
/-- A single intertwiner works on every local group and transports
the polarization. The presentation of the local words uses one
finite index J, for instance the disjoint union of the generators
at all places over two. -/
theorem simultaneous_places [TopologicalSpace K] [T2Space K] [IsTopologicalRing K]
    {Λ : Type} {H : Λ → Type} [∀ l, Group (H l)] [∀ l, TopologicalSpace (H l)]
    (ρ σ : G →* Matrix (Fin n) (Fin n) K) (a : I → G) (u : J → G)
    (size : Fintype.card I = Fintype.card (Fin n) * Fintype.card (Fin n))
    (good : (gram (ρ ∘ a)).det ≠ 0) (eq : testsAgree ρ σ a u)
    (L T : Matrix (Fin n) (Fin n) K) (s : IsUnit L) (t : IsUnit T) (μ : I → K)
    (left : ∀ i, (ρ (a i))ᵀ * L * ρ (a i) = μ i • L)
    (right : ∀ i, (σ (a i))ᵀ * T * σ (a i) = μ i • T)
    (ι : ∀ l, H l →* G) (cr : ∀ l, Continuous (ρ.comp (ι l)))
    (cs : ∀ l, Continuous (σ.comp (ι l)))
    (dense : ∀ l, Dense (Subgroup.closure {g : H l | ι l g ∈ Set.range u} : Set (H l))) :
    ∃ (P : (Matrix (Fin n) (Fin n) K)ˣ) (c : K), c ≠ 0 ∧ P.valᵀ*T*P.val = c • L ∧
      ∀ l g, σ (ι l g) * P.val = P.val * ρ (ι l g) := by
  obtain ⟨P,base,extra⟩ := (tests_iff_frame _ _ _ _ size good).mp eq
  have change (i : I) : (ρ (a i))ᵀ * (P.valᵀ*T*P.val) * ρ (a i) = μ i • (P.valᵀ*T*P.val) := by
    have tr : (ρ (a i))ᵀ * P.valᵀ = P.valᵀ * (σ (a i))ᵀ := by
      rw [← transpose_mul,← transpose_mul,base]
    calc
      _ = (ρ (a i))ᵀ * P.valᵀ * T * (P.val * ρ (a i)) := by simp only [Matrix.mul_assoc]
      _ = P.valᵀ * ((σ (a i))ᵀ * T * σ (a i)) * P.val := by
        rw [tr,← base i]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [right,mul_smul_comm,smul_mul_assoc]
  have inv (i : I) : IsUnit ((ρ ∘ a) i) := (Group.isUnit (a i)).map ρ
  obtain ⟨c,nz,form⟩ := form_unique _ size good inv L _ s
    ((((isUnit_transpose _).mpr P.isUnit).mul t).mul P.isUnit) μ left change
  refine ⟨P,c,nz,form,fun l => local_group _ _ (cr l) (cs l) P.val _ (dense l) ?_⟩
  rintro g ⟨j,hj⟩
  change σ (ι l g) * P.val = P.val * ρ (ι l g)
  rw [← hj]
  exact extra j
end Foundations.NumberTheory.AbelianSurfaces.Scalar.TraceComparison
