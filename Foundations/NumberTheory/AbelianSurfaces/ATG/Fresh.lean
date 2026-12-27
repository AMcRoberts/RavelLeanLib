import Foundations.NumberTheory.AbelianSurfaces.ATG.LocalCode
namespace Foundations.NumberTheory.AbelianSurfaces.ATG
open Scalar Scalar.Betti Scalar.ArithmeticDiagram Scalar.Cusp Matrix NumberField
open Classical
noncomputable section

variable {p : ℕ} {bad : Finset (Surface.Place ℚ)}
    (K : Subgroup FiniteG) [∀ a, Fintype (Sheets K a)]
    (compact : IsCompact (K : Set FiniteG))
    (c : Good p bad × Fin 3 → ℂ)

def part (i : Good p bad × Fin 3) :=
  c i / (Fintype.card (Sheets K (heckeElement ℚ p bad i)) : ℂ)

def relative (i : Good p bad × Fin 3) :=
  part K c i / scale ℚ (heckeElement ℚ p bad i)

def factors (b : FiniteG) (v : Good p bad) :=
  relative K c (v,mode K v b)

def amplitude (b : FiniteG) := scale ℚ b * ∏ᶠ v, factors K c b v

def CentralData := ∀ v, c (v,0) = countCharacter K (heckeElement ℚ p bad) (v,0)

theorem relative_zero (central : CentralData K c) (v : Good p bad) :
    relative K c (v,0) = 1 := by
  rw [relative,part,central v,countCharacter,sheetCount,mul_div_cancel_left₀ _ (sheet_nonzero K _),
    div_self (scale_ne _)]

theorem amplitude_one (central : CentralData K c) : amplitude K c 1 = 1 := by
  rw [amplitude,map_one,one_mul]
  exact finprod_eq_one_of_forall_eq_one fun v => by
    rw [factors,mode_identity,relative_zero K c central]

include compact in
theorem amplitude_level (b : FiniteG) (k : FiniteG) (hk : k ∈ K) :
    amplitude K c (b*k) = amplitude K c b := by
  have keep (v : Good p bad) : mode K v (b*k) = mode K v b := by
    simpa using mode_level K compact v b 1 ⟨k,hk⟩
  simp only [amplitude,map_mul,scale_level K compact _ hk,mul_one,factors,keep]

theorem amplitude_rational : CentralLaw (amplitude K c) := by
  intro g r sc b
  have keep (v : Good p bad) : mode K v (finiteMap ℚ g * b) = mode K v b :=
    scalar_mode K v _ (scalar_finite_central g r sc) (local_rat g r sc _) _
  simp only [amplitude,factors,keep,← mul_assoc,← scale_central g r sc b]

theorem amplitude_center (central : CentralData K c) (v : Good p bad) (b : FiniteG) :
    amplitude K c (b * heckeElement ℚ p bad (v,0)) = part K c (v,0) * amplitude K c b := by
  let z := heckeElement ℚ p bad (v,0)
  have eq : part K c (v,0) = scale ℚ z :=
    (div_eq_one_iff_eq (scale_ne _)).mp (relative_zero K c central v)
  have keep (u : Good p bad) := scalar_mode K u _ (central_commutes p bad v)
    (local_central v (placeOf u)) b
  rw [Subgroup.mem_center_iff.mp (central_commutes p bad v),eq]
  simp only [amplitude,factors,keep,map_mul,mul_assoc,z]

def FiniteUse (K : Subgroup FiniteG) (p : ℕ) (bad : Finset (Surface.Place ℚ)) (b : FiniteG) :=
  Set.Finite {v : Good p bad | ¬ Unused K v b}

omit [∀ a, Fintype (Sheets K a)] in
theorem finite_one : FiniteUse K p bad 1 := by
  simp [FiniteUse,unused_one]

omit [∀ a, Fintype (Sheets K a)] in
theorem finite_child (b : FiniteG) (fin : FiniteUse K p bad b) (v : Good p bad)
    (j : Fin 3) (k : K) :
    FiniteUse K p bad (b * (k.val * heckeElement ℚ p bad (v,j))) := by
  apply (Set.Finite.insert v fin).subset
  intro u hu
  by_cases same : u = v
  · exact Or.inl same
  · exact Set.mem_insert_of_mem _ fun h => hu (unused_away K v u same j b k h)

include compact in
theorem fresh_step (central : CentralData K c) (b : FiniteG)
    (fin : FiniteUse K p bad b) (v : Good p bad) (j : Fin 3) (k : K)
    (unused : Unused K v b) :
    amplitude K c (b * (k.val * heckeElement ℚ p bad (v,j))) =
      part K c (v,j) * amplitude K c b := by
  let a := b * (k.val * heckeElement ℚ p bad (v,j))
  let w (u : Good p bad) := if u = v then relative K c (v,j) else 1
  have fs : Function.HasFiniteMulSupport (factors K c b) := by
    apply Set.Finite.subset fin
    intro u hu used
    exact hu (by rw [factors,unused_zero K compact u b used,relative_zero K c central])
  have ws : Function.HasFiniteMulSupport w := by
    apply (Set.finite_singleton v).subset
    intro u hu
    exact by_contra fun ne => hu (if_neg ne)
  have split (u : Good p bad) : factors K c a u = factors K c b u * w u := by
    by_cases same : u = v
    · subst u
      simp only [a,w,factors,mode_here K compact v j b k unused,unused_zero K compact v b unused,
        relative_zero K c central,if_true,one_mul]
    · simp only [a,w,factors,mode_away K compact v u same j b k,if_neg same,mul_one]
  have val : ∏ᶠ u, w u = relative K c (v,j) := by
    rw [finprod_eq_single w v (fun u hu => if_neg hu),show w v = _ from if_pos rfl]
  have same : (∏ᶠ u, factors K c a u) =
      (∏ᶠ u, factors K c b u) * relative K c (v,j) := by
    simp only [split,finprod_mul_distrib fs ws,val]
  change scale ℚ a * (∏ᶠ u, factors K c a u) = _
  rw [same,amplitude,relative]
  unfold a
  rw [map_mul,map_mul,scale_level K compact k.val k.property,one_mul]
  have nz := scale_ne (heckeElement ℚ p bad (v,j))
  field_simp

include compact in
theorem fresh_sum (central : CentralData K c) (b : FiniteG)
    (fin : FiniteUse K p bad b) (v : Good p bad) (j : Fin 3)
    (unused : Unused K v b) :
    ∑ s : Sheets K (heckeElement ℚ p bad (v,j)), amplitude K c (b * stepAt K _ s) =
      c (v,j) * amplitude K c b := by
  have nz := sheet_nonzero K (heckeElement ℚ p bad (v,j))
  simp only [stepAt,fresh_step K compact c central b fin v j _ unused]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,part,← mul_assoc,mul_div_cancel₀ _ nz]

include compact in
theorem central_sum (central : CentralData K c) (b : FiniteG) (v : Good p bad) :
    ∑ s : Sheets K (heckeElement ℚ p bad (v,0)), amplitude K c (b * stepAt K _ s) =
      c (v,0) * amplitude K c b := by
  have step (s : Sheets K (heckeElement ℚ p bad (v,0))) :
      amplitude K c (b * stepAt K _ s) = part K c (v,0) * amplitude K c b := by
    rw [stepAt,← mul_assoc,amplitude_center K c central,amplitude_level K compact c _ _ s.out.property]
  have nz := sheet_nonzero K (heckeElement ℚ p bad (v,0))
  simp only [step,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,part,← mul_assoc,mul_div_cancel₀ _ nz]

abbrev Label (p : ℕ) (bad : Finset (Surface.Place ℚ)) := Good p bad × Fin 3

/-- No place is used twice in the word. -/
def DistinctPlaces (w : List (Label p bad)) := (w.map Prod.fst).Nodup

include compact in
theorem fresh_word (central : CentralData K c) (w : List (Label p bad)) (b : FiniteG)
    (fin : FiniteUse K p bad b) (nodup : DistinctPlaces w)
    (fresh : ∀ i ∈ w, Unused K i.1 b) :
    ∑ u, amplitude K c (b * endpoint K (w.map (heckeElement ℚ p bad)) u) =
      (w.map c).prod * amplitude K c b := by
  induction w generalizing b with
  | nil =>
    change (∑ _ : Unit, amplitude K c (b*1)) = 1 * amplitude K c b
    simp
  | cons i w ih =>
    obtain ⟨v,j⟩ := i
    obtain ⟨miss,nd⟩ := List.nodup_cons.mp nodup
    let y := heckeElement ℚ p bad (v,j)
    have pre (s : Sheets K y) (i : Label p bad) (hi : i ∈ w) :
        Unused K i.1 (b * stepAt K y s) := by
      have ne : i.1 ≠ v := fun e => miss (List.mem_map.mpr ⟨i,hi,e⟩)
      exact unused_away K v i.1 ne j b s.out (fresh i (List.mem_cons_of_mem _ hi))
    have sub (s : Sheets K y) := ih (b * stepAt K y s)
      (finite_child K b fin v j s.out) nd (pre s)
    change (∑ u : Sheets K y × History K (w.map (heckeElement ℚ p bad)),
      amplitude K c (b * (stepAt K y u.1 * endpoint K _ u.2))) =
        (c (v,j) * (w.map c).prod) * amplitude K c b
    rw [Fintype.sum_prod_type]
    simp only [← mul_assoc,sub,← Finset.mul_sum]
    rw [fresh_sum K compact c central b fin v j (fresh _ (List.mem_cons_self))]
    ring
end
end Foundations.NumberTheory.AbelianSurfaces.ATG

