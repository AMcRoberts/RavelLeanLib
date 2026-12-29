import Foundations.NumberTheory.AbelianSurfaces.Scalar.SiegelSheetRotation

namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Betti.ThetaTest
open Matrix NumberField IsDedekindDomain Places ArithmeticDiagram SpinSheets
open scoped NumberField.AdeleRing Classical
noncomputable section
local notation "R" => 𝔸ᶠ[ℚ]

def moves (t : FinitePart ℚ) (j : Sheets principalFour t) := (Quotient.out j).val * t

theorem sheet_factor (t : FinitePart ℚ) (k : principalFour) :
    ∃ u : principalFour, k.val * t = moves t (QuotientGroup.mk k) * u.val := by
  let j : Sheets principalFour t := QuotientGroup.mk k
  have h : (QuotientGroup.mk j.out : Sheets principalFour t) = QuotientGroup.mk k :=
    Quotient.out_eq' j
  rw [QuotientGroup.eq,mem_overlap] at h
  refine ⟨⟨_,h⟩,?_⟩
  change k.val*t = j.out.val * t * (t⁻¹ * ((j.out)⁻¹*k : principalFour).val * t)
  simp only [Subgroup.coe_mul,Subgroup.coe_inv,mul_assoc,mul_inv_cancel_left]

private theorem same_level {G : Type} [Group G] (K : Subgroup G)
    (a b g : G) (u : K) (eq : a = b * u.val) (h : b⁻¹ * g * b ∈ K) :
    a⁻¹ * g * a ∈ K := by
  rw [eq,_root_.mul_inv_rev,← mul_assoc, mul_assoc _ _ g, mul_assoc u.val⁻¹]
  exact K.mul_mem (K.mul_mem (K.inv_mem u.property) h) u.property

theorem sheet_stable (t : FinitePart ℚ) (k : principalFour) {g : FinitePart ℚ}
    (hg : g ∈ translationLevel (moves t)) :
    (k.val * t)⁻¹ * g * (k.val * t) ∈ principalFour := by
  obtain ⟨u,eq⟩ := sheet_factor t k
  have h := ((translationLevel_iff _ _).mp hg).2 (QuotientGroup.mk k)
  exact same_level principalFour _ _ g u eq h

def mat (w : RatPlace) (g : FinitePart ℚ) := (standard R g).val.map (Deck.ev w)

theorem mat_mul (w : RatPlace) (g h : FinitePart ℚ) :
    mat w (g*h) = mat w g * mat w h := by
  rw [mat,map_mul,Units.val_mul,Matrix.map_mul]
  rfl

theorem cap_of_level {g : FinitePart ℚ} (hg : g ∈ principalFour) (w : RatPlace) (i j : Index) :
    Valued.v (mat w g i j) ≤ 1 := hg.1.1 i j w

variable {p : ℕ} {bad : Finset (Surface.Place ℚ)} (v : Surface.Away ℚ p bad)
local notation "U₀" => loc v.val
local notation "P" => πv v.val

theorem off_support (hp : 2 < prime v) : loc v.val ∉ fourSupport := by
  intro h
  exact hp.ne (Central.support_two h).symm

def topFlag : Index → ℕ := Sum.elim (fun _ => 1) (fun _ => 0)
def botFlag : Index → ℕ := Sum.elim (fun _ => 0) (fun _ => 1)

theorem tower_mat (d : ℕ) (w : RatPlace) :
    mat w (tower v d) = Matrix.diagonal (fun i : Index =>
      ((localUniformizer ℚ v.val).val w)^(botFlag i * depth v.val d)) := by
  rw [mat,spin_matrix,diagonal_map (map_zero _)]
  congr 1
  funext i
  cases i <;> simp [botFlag,map_pow]
  rfl

theorem entry_depth_at (hp : 2 < prime v) (d : ℕ) {g : FinitePart ℚ}
    (hg : g ∈ translationLevel (moves (tower v d))) (i j : Index) (ne : i ≠ j) :
    Valued.v (mat U₀ g i j) ≤ Valued.v (P ^ depth v.val d) := by
  obtain ⟨s,a,b,ra,cb⟩ := cover i j ne
  let k : principalFour := ⟨turn U₀ s,turn_mem (off_support v hp) s⟩
  let t := tower v d
  let h := (k.val * t)⁻¹ * g * (k.val * t)
  have level : h ∈ principalFour := sheet_stable t k hg
  have align : (k.val⁻¹ * g * k.val) * t = t * h := by
    unfold h
    rw [_root_.mul_inv_rev]
    simp only [mul_assoc,mul_inv_cancel_left]
  have matrix := congrArg (mat U₀) align
  have front : mat U₀ k.val = rot (Deck.Loc U₀) s :=
    (localRot_read U₀ U₀ s).trans (if_pos rfl)
  have back : mat U₀ k.val⁻¹ = (rot (Deck.Loc U₀) s)ᵀ := by
    change ((localRot U₀ s)ᵀ).map (Deck.ev U₀) = _
    rw [Matrix.transpose_map,localRot_read,if_pos rfl]
  unfold t at matrix
  rw [mat_mul,mat_mul,mat_mul,mat_mul,front,back,tower_mat] at matrix
  have e := congrArg (fun X : Four (Deck.Loc U₀) => X (.inr a) (.inl b)) matrix
  simp only [Matrix.mul_diagonal,Matrix.diagonal_mul,botFlag,Sum.elim_inl,Sum.elim_inr,
    zero_mul,one_mul,pow_zero,mul_one,rotated_entry,ra,cb] at e
  have cap := cap_of_level level U₀ (.inr a) (.inl b)
  have res := mul_le_of_le_one_right (show 0 ≤ Valued.v (P ^ depth v.val d) from zero_le) cap
  change Valued.v (((localUniformizer ℚ v.val).val U₀) ^ depth v.val d) *
    Valued.v (mat U₀ h (.inr a) (.inl b)) ≤ _ at res
  rw [← map_mul,← e] at res
  split at res
  · rwa [Valuation.map_neg] at res
  exact res

#print axioms entry_depth_at
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Betti.ThetaTest
