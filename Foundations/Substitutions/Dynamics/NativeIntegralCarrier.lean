import Foundations.Substitutions.Dynamics.NativeWordRealization

/-! Actual native source witnesses force the UNLOCALIZED original integer
letter lattice, not an arbitrary larger power-basis lattice. No determinant
one or norm condition is used. Lattice membership remains weaker than source
admissibility and is not substituted for it. -/
namespace PisotSpec

variable {n : ℕ}

def originalIntegerCast : (Fin n → ℤ) →ₗ[ℤ] (Fin n → ℚ) where
  toFun D a := (D a : ℚ)
  map_add' D E := by funext a; simp
  map_smul' c D := by funext a; simp [Pi.smul_apply,smul_eq_mul]

def originalIntegerImage (n : ℕ) : Submodule ℤ (Fin n → ℚ) :=
  (originalIntegerCast (n := n)).range

theorem wordCounts_mem_originalIntegerImage (w : List (Fin n)) :
    wordCounts w∈originalIntegerImage n := by
  refine ⟨fun a => (w.count a : ℤ),?_⟩
  funext a
  simp [originalIntegerCast,wordCounts]

theorem single_mem_originalIntegerImage (a : Fin n) :
    (Pi.single a (1 : ℚ))∈originalIntegerImage n := by
  refine ⟨Pi.single a 1,?_⟩
  funext b
  by_cases same : b=a <;> simp [originalIntegerCast,Pi.single_apply,same]

/-- The original integer lift comes from the SAME four source cuts,
with their global return subtracted in the original basis. -/
theorem realOverlap_has_integral_lift (sigma : Subst n) (beta : ℝ)
    (ell : Fin n → ℝ) (o : Subst.Overlap n)
    (realized : sigma.RealOverlap beta ell o) :
    ∃ D∈originalIntegerImage n, Lam ell D=o.2.2 := by
  obtain ⟨depth,root,i,j,r₁,r₂,hi,hj,h₁,h₂,same,plus,minus,offset,overlap⟩ := realized
  let w := sigma.iter depth root
  refine ⟨wordCounts (w.take j)-wordCounts (w.take i)-wordCounts (w.take r₁)+wordCounts (w.take r₂),?_,?_⟩
  · exact (originalIntegerImage n).add_mem
      ((originalIntegerImage n).sub_mem
        ((originalIntegerImage n).sub_mem (wordCounts_mem_originalIntegerImage _) (wordCounts_mem_originalIntegerImage _))
        (wordCounts_mem_originalIntegerImage _)) (wordCounts_mem_originalIntegerImage _)
  · rw [Lam_add,Lam_sub,Lam_sub,Lam_wordCounts,Lam_wordCounts,Lam_wordCounts,Lam_wordCounts,offset]
    unfold Subst.pos
    ring

theorem realized_original_state_integral (sigma : Subst n)
    (irreducible : Irreducible (sigma.mat.charpoly.map (Int.castRingHom ℚ)))
    (beta : ℝ) (ell : Fin n → ℝ) (lengths : sigma.LengthVec beta ell)
    (v : OriginalOverlap n) (realized : sigma.RealOverlap beta ell (originalProjection ell v)) :
    v.2.2∈originalIntegerImage n := by
  obtain ⟨D,integral,lift⟩ := realOverlap_has_integral_lift sigma beta ell (originalProjection ell v) realized
  have same : D=v.2.2 := Lam_injective_of_irreducible sigma irreducible beta ell lengths lift
  exact same ▸ integral

theorem maxLift_mem_originalIntegerImage (ell : Fin n → ℝ) (D E : Fin n → ℚ)
    (hD : D∈originalIntegerImage n) (hE : E∈originalIntegerImage n) :
    maxLift ell D E∈originalIntegerImage n := by
  unfold maxLift
  split_ifs <;> assumption

theorem minLift_mem_originalIntegerImage (ell : Fin n → ℝ) (D E : Fin n → ℚ)
    (hD : D∈originalIntegerImage n) (hE : E∈originalIntegerImage n) :
    minLift ell D E∈originalIntegerImage n := by
  unfold minLift
  split_ifs <;> assumption

theorem original_interval_integral (ell : Fin n → ℝ) (v : OriginalOverlap n)
    (integral : v.2.2∈originalIntegerImage n) :
    originalIntervalCharge ell v∈originalIntegerImage n := by
  unfold originalIntervalCharge intervalCharge
  apply maxLift_mem_originalIntegerImage
  · exact (originalIntegerImage n).zero_mem
  · apply (originalIntegerImage n).sub_mem
    · apply minLift_mem_originalIntegerImage
      · exact (originalIntegerImage n).add_mem (originalIntegerImage n).zero_mem (single_mem_originalIntegerImage _)
      · exact (originalIntegerImage n).add_mem integral (single_mem_originalIntegerImage _)
    · exact maxLift_mem_originalIntegerImage ell _ _ (originalIntegerImage n).zero_mem integral

theorem originalIntegerImage_incidence (sigma : Subst n) (D : Fin n → ℚ)
    (integral : D∈originalIntegerImage n) :
    (sigma.mat.map (Int.castRingHom ℚ)).mulVec D∈originalIntegerImage n := by
  obtain ⟨Z,rfl⟩ := integral
  refine ⟨sigma.mat.mulVec Z,?_⟩
  funext a
  simp [originalIntegerCast,Matrix.mulVec,dotProduct]

theorem integral_original_child (sigma : Subst n) (v : OriginalOverlap n)
    (integral : v.2.2∈originalIntegerImage n) (j k : ℕ)
    (hj : j<(sigma.img v.1).length) (hk : k<(sigma.img v.2.1).length) :
    (originalChild sigma v j k hj hk).2.2∈originalIntegerImage n := by
  change (sigma.mat.map (Int.castRingHom ℚ)).mulVec v.2.2+
    wordCounts ((sigma.img v.2.1).take k)+(-1 : ℚ) • wordCounts ((sigma.img v.1).take j)∈_
  rw [neg_one_smul]
  exact (originalIntegerImage n).add_mem
    ((originalIntegerImage n).add_mem (originalIntegerImage_incidence sigma _ integral)
      (wordCounts_mem_originalIntegerImage _))
    ((originalIntegerImage n).neg_mem (wordCounts_mem_originalIntegerImage _))

/-- Every state and interval vector in the complete actual finite model
is original-integral. All source realization and graph data are retained. -/
theorem native_trap_fully_integral_graph (sigma : Subst n)
    (irreducible : Irreducible (sigma.mat.charpoly.map (Int.castRingHom ℚ)))
    (beta : ℝ) (positive_beta : 0<beta) (ell : Fin n → ℝ)
    (lengths : sigma.LengthVec beta ell)
    (T : Finset (Subst.Overlap n)) (seed : Subst.Overlap n) (root : seed∈T)
    (realized : sigma.RealOverlap beta ell seed)
    (legal : ∀ o∈T, Subst.IsOverlap ell o ∧ ¬Subst.coincident o)
    (closed : ∀ o∈T, ∀ c, sigma.IsChild beta ell o c → c∈T) :
    ∃ W : Set (OriginalOverlap n), ∃ finite : W.Finite,
      ∃ closedW : OriginalClosed sigma ell W,
        W.Nonempty ∧ (∃ v∈W, originalProjection ell v=seed) ∧
        (∀ v∈W, Subst.IsOverlap ell (originalProjection ell v) ∧
          ¬Subst.coincident (originalProjection ell v) ∧ sigma.RealOverlap beta ell (originalProjection ell v) ∧
          v.2.2∈originalIntegerImage n ∧ originalIntervalCharge ell v∈originalIntegerImage n) ∧
        (∀ v∈W, originalExchange v∈W) ∧ 2*n≤W.ncard ∧
        (letI : Fintype W := finite.fintype;
          sigma.mat.charpoly.map (Int.castRingHom ℚ) ∣
            (originalGraphMatrix sigma ell W closedW).charpoly.map (Int.castRingHom ℚ)) := by
  obtain ⟨W,finite,closedW,nonempty,lift,legalW,exchange,budget,spectrum⟩ :=
    native_trap_fully_realized_graph sigma irreducible beta positive_beta ell lengths T seed root realized legal closed
  refine ⟨W,finite,closedW,nonempty,lift,?_,exchange,budget,spectrum⟩
  intro v hv
  have h := legalW v hv
  have integral := realized_original_state_integral sigma irreducible beta ell lengths v h.2.2
  exact ⟨h.1,h.2.1,h.2.2,integral,original_interval_integral ell v integral⟩

end PisotSpec
