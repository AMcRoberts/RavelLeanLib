/- Ravel Project, various models
The lattice version of the return-family argument in ResetBranching.
For Dan Rust's common-matrix construction the displacement is supplied
by a lattice point, so a separate source realization is unnecessary. -/
import Foundations.Substitutions.Dynamics.LatticeNoTrap

namespace PisotSpec.AdelicSadic
open Matrix Subst NonunitReturnSeparation OrderedSourceRefinement StaggeredReturnFamily
open OrderedResidueSupport OrderedShiftTurns ExposedPairExclusion DigitOccupancy SignedBlockBudget
open NormGapPacking LevelBalance RareJointZero
open ResetBranching
variable {n : ℕ} {sigma : Subst n} {beta : ℝ} {ell : Fin n → ℝ}

theorem no_lattice_trap (hn : 2 ≤ n) (pisot : IsPisotPoly sigma.mat.charpoly beta)
    (irr : Irreducible ((sigma.mat.map (Int.castRingHom ℚ)).charpoly))
    (lengths : sigma.LengthVec beta ell) {T : Finset (Overlap n)}
    (trap : sigma.IsTrapSet beta ell T) (o : Overlap n) (ho : o ∈ T)
    (lattice : ∃ z, observedLength ell z = o.2.2) : False := by
  classical
  have hb := zero_lt_one.trans pisot.2.1
  obtain ⟨z,hz⟩ := lattice
  let P : Tile n := (o.1,0)
  let Q : Tile n := (o.2.1,z)
  have initial := trap.overlap o ho
  have lQ : lft ell Q = lft ell P + o.2.2 := by
    change observedLength ell z = observedLength ell 0 + _
    rw [hz,RecurrentLoops.obs_zero,zero_add]
  have eP : ell P.1 = ell o.1 := rfl
  have eQ : ell Q.1 = ell o.2.1 := rfl
  have bad (c) (hc : c ∈ T) (off : c.2.2 = 0) (eq : c.1 = c.2.1) : False :=
    trap.noncoin c hc ⟨eq,off⟩
  let R : Fin n → Fin n → Prop := fun a b => a = b
  have symm (a b) : R a b → R b a := Eq.symm
  have inside (m : ℕ) : ∀ c ∈ wordIter (sigma.trapSub beta ell) m o, c ∈ T := by
    induction m with
    | zero => intro c hc; simp only [wordIter, List.mem_singleton] at hc; exact hc ▸ ho
    | succ m ih =>
      intro c hc
      obtain ⟨b,hb',hc⟩ := List.mem_flatMap.mp hc
      exact trap.closed b (ih b hb') c (sigma.trapSub_mem lengths hb (trap.overlap b (ih b hb')) hc)
  have P1 : P.1 = o.1 := rfl
  have Q1 : Q.1 = o.2.1 := rfl
  have hit (m : ℕ) (A B : Tile n) (a : Below sigma m P A) (b : Below sigma m Q B)
      (e : A.2 = B.2) : ¬ R A.1 B.1 := by
    obtain ⟨pairs,complete,_,labels⟩ := indexed_literal_sweep_every_depth sigma lengths hb o initial m
    obtain ⟨p,hp,rfl⟩ := a
    obtain ⟨q,hq,rfl⟩ := b
    have l := lft_index lengths m P p (sigma.iter m P.1)[p]
    have l' := lft_index lengths m Q q (sigma.iter m Q.1)[q]
    simp only [lft] at l l'
    simp only at e
    rw [e] at l
    rw [l] at l'
    simp only [P1] at hp l' ⊢
    simp only [Q1] at hq l' ⊢
    simp only [lft] at lQ
    let z : Pair (sigma.iter m o.1) (sigma.iter m o.2.1) := (⟨p,hp⟩,⟨q,hq⟩)
    have flat : (OrderedSourceRefinement.read ell (beta^m*o.2.2) z).2.2 = 0 := by
      simp only [OrderedSourceRefinement.read, z]
      rw [lQ] at l'
      linarith
    have legal : IsOverlap ell (OrderedSourceRefinement.read ell (beta^m*o.2.2) z) := by
      refine ⟨?_,?_⟩
      · rw [flat]; exact lengths.1 _
      · rw [flat]; linarith [lengths.1 (OrderedSourceRefinement.read ell (beta^m*o.2.2) z).2.1]
    have inT : OrderedSourceRefinement.read ell (beta^m*o.2.2) z ∈ T := by
      apply inside m
      rw [← labels]
      exact List.mem_map.mpr ⟨⟨z,legal⟩,complete _,rfl⟩
    exact bad _ inT flat
  have ne : P ≠ Q := by
    intro h
    have z : o.2.2 = 0 := by rw [← h] at lQ; linarith
    refine bad o ho z ?_
    rw [← P1, ← Q1, h]
  apply LatticeNoTrap.no_pair_family hn pisot irr lengths
    (lo := max (lft ell P) (lft ell Q)) (hi := min (rgt ell P) (rgt ell Q)) ne
  have rP : rgt ell P = lft ell P + ell o.1 := by rw [← eP]; rfl
  have rQ : rgt ell Q = lft ell Q + ell o.2.1 := by rw [← eQ]; rfl
  have p₁ := lengths.1 o.1
  have p₂ := lengths.1 o.2.1
  refine ⟨?_,?_,?_⟩
  · rw [rP, rQ, lQ]
    exact max_lt (lt_min (by linarith) (by linarith [initial.2]))
      (lt_min (by linarith [initial.1]) (by linarith))
  · intro Z hZ
    rcases Finset.mem_insert.mp hZ with rfl | hZ
    · exact ⟨le_max_left _ _,min_le_left _ _⟩
    · rw [Finset.mem_singleton.mp hZ]
      exact ⟨le_max_right _ _,min_le_right _ _⟩
  · intro C hC D hD nCD m A B a b _ _ e
    rcases Finset.mem_insert.mp hC with hC | hC <;> rcases Finset.mem_insert.mp hD with hD | hD
    · exact absurd (hC.trans hD.symm) nCD
    · rw [hC] at a; rw [Finset.mem_singleton.mp hD] at b
      exact hit m A B a b e
    · rw [Finset.mem_singleton.mp hC] at a; rw [hD] at b
      exact fun h => hit m B A b a e.symm (symm _ _ h)
    · exact absurd ((Finset.mem_singleton.mp hC).trans (Finset.mem_singleton.mp hD).symm) nCD

end PisotSpec.AdelicSadic
