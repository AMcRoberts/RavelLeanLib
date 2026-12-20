/- Ravel Project, various models
Strict integral comparison of the unframed deformations in
prop:native-taylor-augmentation, including the alternating form. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.TaylorFrame
import Foundations.NumberTheory.AbelianSurfaces.Scalar.JointTests
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Taylor
open Matrix TraceComparison
variable {R K n G : Type} [CommRing R] [Field K] [Fintype n] [DecidableEq n] [Group G]

theorem scalar_commutant (ρ : G →* Mat n R) (a : n × n → G)
    (basis : IsUnit (coordinates (ρ ∘ a))) (Z : Mat n R)
    (comm : ∀ g, ρ g * Z = Z * ρ g) : ∃ c : R, Z = scalar n c := by
  have h : Z ∈ Set.center (Mat n R) := by
    rw [Semigroup.mem_center_iff]
    intro X
    obtain ⟨v,rfl⟩ := coordinates_onto _ basis X
    simp only [combination,Function.comp_apply,Finset.sum_mul,Finset.mul_sum,
      smul_mul_assoc,mul_smul_comm,comm]
  rw [Matrix.center_eq_scalar_image] at h
  obtain ⟨c,_,e⟩ := h
  exact ⟨c,e.symm⟩

theorem strict_similitude (φ : R →+* K) (units : ∀ x, φ x ≠ 0 → IsUnit x)
    (ρ σ : G →* Mat n R) (a : n × n → G) (o : n)
    (basis : ((coordinates (ρ ∘ a)).map φ).det ≠ 0)
    (res : ∀ g, (ρ g).map φ = (σ g).map φ)
    (same : ∀ g, (ρ g).trace = (σ g).trace)
    (L : (Mat n R)ˣ) (μ : G → R)
    (left : ∀ g, (ρ g)ᵀ * L.val * ρ g = μ g • L.val)
    (right : ∀ g, (σ g)ᵀ * L.val * σ g = μ g • L.val) :
    ∃ (P : (Mat n R)ˣ) (c : R), P.val.map φ = 1 ∧ φ c = 1 ∧ IsUnit c ∧
      P.valᵀ * L.val * P.val = c • L.val ∧ ∀ g, σ g * P.val = P.val * ρ g := by
  obtain ⟨P,red,inter⟩ := strict_frame φ units ρ σ a o basis res same
  have u : IsUnit (coordinates (ρ ∘ a)) := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    apply units
    rw [RingHom.map_det]; exact basis
  let T := P.valᵀ * L.val * P.val
  have law (g) : (ρ g)ᵀ * T * ρ g = μ g • T := by
    have tr : (ρ g)ᵀ * P.valᵀ = P.valᵀ * (σ g)ᵀ := by
      rw [← transpose_mul,← transpose_mul,inter]
    calc
      _ = (ρ g)ᵀ * P.valᵀ * L.val * (P.val * ρ g) := by simp only [T,Matrix.mul_assoc]
      _ = P.valᵀ * ((σ g)ᵀ * L.val * σ g) * P.val := by
        rw [tr,← inter g]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [right,mul_smul_comm,smul_mul_assoc]
  let Z := (↑L⁻¹ : Mat n R)*T
  have eq : L.val * Z = T := by simp [Z,← Matrix.mul_assoc]
  have comm (g) : ρ g * Z = Z * ρ g := by
    apply (((isUnit_transpose _).mpr ((Group.isUnit g).map ρ)).mul L.isUnit).mul_left_cancel
    calc
      _ = ((ρ g)ᵀ * L.val * ρ g) * Z := by simp only [Matrix.mul_assoc]
      _ = μ g • T := by rw [left,smul_mul_assoc,eq]
      _ = (ρ g)ᵀ * (L.val * Z) * ρ g := by rw [eq,law]
      _ = _ := by simp only [Matrix.mul_assoc]
  obtain ⟨c,hc⟩ := scalar_commutant ρ a u Z comm
  have scale : T = c • L.val := by
    rw [← eq,hc,Matrix.scalar_apply,← Matrix.smul_eq_mul_diagonal]
  have redT : T.map φ = L.val.map φ := by
    unfold T
    rw [Matrix.map_mul,Matrix.map_mul,Matrix.transpose_map,red,transpose_one,one_mul,mul_one]
  have one : Z.map φ = 1 := by
    unfold Z
    rw [Matrix.map_mul,redT,← Matrix.map_mul,Units.inv_mul]
    exact map_one φ.mapMatrix
  have rc : φ c = 1 := by
    rw [hc] at one
    simpa [Matrix.scalar_apply] using congrArg (fun X : Mat n K => X o o) one
  exact ⟨P,c,red,rc,units _ (by rw [rc]; exact one_ne_zero),scale,inter⟩

/-- Use a single joint quotient at each order. A successful table on
the quotient gives the global trace identities, including at the
removed primes. Availability of these samples is separate. -/
theorem traces_from_tables [IsNoetherianRing R] [IsLocalRing R] {d : ℕ} [NeZero d]
    {S : Type} (D : Ideal R) (proper : D ≠ ⊤)
    (ρ σ : G →* Mat (Fin d) R)
    (Q : ℕ → Type) [∀ k, Group (Q k)] [∀ k, Fintype (Q k)] [∀ k, DecidableEq (Q k)]
    (q : ∀ k, G →* Q k)
    (A B : ∀ k, Q k →* Mat (Fin d) (R ⧸ D^k))
    (left : ∀ k g, A k (q k g) = (ρ g).map (Ideal.Quotient.mk (D^k)))
    (right : ∀ k g, B k (q k g) = (σ g).map (Ideal.Quotient.mk (D^k)))
    (f : ∀ k, S → Q k) (ws : ∀ k, List (Witness S (Q k)))
    (same : ∀ k, ∀ w ∈ ws k, (A k (f k w.1)).charpoly = (B k (f k w.1)).charpoly)
    (cover : ∀ k, (table (f k) (ws k) id).isSome = true)
    (g : G) : (ρ g).trace = (σ g).trace := by
  apply sub_eq_zero.mp
  apply jet_separates D proper
  intro k
  rw [map_sub,sub_eq_zero,AddMonoidHom.map_trace,AddMonoidHom.map_trace,← left,← right]
  obtain ⟨w,hw,he⟩ := (table_complete _ _ _).mp (cover k) (q k g)
  change evaluate (f k) w = q k g at he
  rw [← he]
  cases subsingleton_or_nontrivial (R ⧸ D^k) with
  | inl h => exact Subsingleton.elim _ _
  | inr h => exact sample_compare (NeZero.pos d) (A k) (B k) (f k) w (same k w hw)

/-- The same integral frame works on the entire group and is a
similitude congruent to the identity, with multiplier reducing to one. -/
theorem strict_from_tables [IsNoetherianRing R] [IsLocalRing R] {d : ℕ} [NeZero d]
    {S : Type} (D : Ideal R) (proper : D ≠ ⊤)
    (ρ σ : G →* Mat (Fin d) R)
    (Q : ℕ → Type) [∀ k, Group (Q k)] [∀ k, Fintype (Q k)] [∀ k, DecidableEq (Q k)]
    (q : ∀ k, G →* Q k)
    (A B : ∀ k, Q k →* Mat (Fin d) (R ⧸ D^k))
    (left : ∀ k g, A k (q k g) = (ρ g).map (Ideal.Quotient.mk (D^k)))
    (right : ∀ k g, B k (q k g) = (σ g).map (Ideal.Quotient.mk (D^k)))
    (f : ∀ k, S → Q k) (ws : ∀ k, List (Witness S (Q k)))
    (same : ∀ k, ∀ w ∈ ws k, (A k (f k w.1)).charpoly = (B k (f k w.1)).charpoly)
    (cover : ∀ k, (table (f k) (ws k) id).isSome = true)
    (φ : R →+* K) (units : ∀ x, φ x ≠ 0 → IsUnit x)
    (a : Fin d × Fin d → G)
    (basis : ((coordinates (ρ ∘ a)).map φ).det ≠ 0)
    (res : ∀ g, (ρ g).map φ = (σ g).map φ)
    (L : (Mat (Fin d) R)ˣ) (μ : G → R)
    (leftForm : ∀ g, (ρ g)ᵀ * L.val * ρ g = μ g • L.val)
    (rightForm : ∀ g, (σ g)ᵀ * L.val * σ g = μ g • L.val) :
    ∃ (P : (Mat (Fin d) R)ˣ) (c : R), P.val.map φ = 1 ∧ φ c = 1 ∧ IsUnit c ∧
      P.valᵀ * L.val * P.val = c • L.val ∧ ∀ g, σ g * P.val = P.val * ρ g := by
  exact strict_similitude φ units ρ σ a 0 basis res
    (traces_from_tables D proper ρ σ Q q A B left right f ws same cover) L μ leftForm rightForm
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Taylor
