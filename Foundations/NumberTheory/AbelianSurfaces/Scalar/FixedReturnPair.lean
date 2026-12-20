/- Ravel Project, various models
Choose one legal source segment before any refinement.  The two
arithmetic paths use the cyclic order of NoRealTrap.no_real_trap. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.StripCount
import Foundations.Substitutions.Dynamics.PisotPrimitive
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open PisotSpec PisotSpec.Subst PisotSpec.TileChains PisotSpec.SlowSpan
noncomputable section
variable {n : ℕ} (sigma : Subst n) (a b : Fin n)

theorem return_segment (ne : a ≠ b) (hp : sigma.IrredPisot) (root : Fin n) :
    ∃ (k : ℕ) (l u r : List (Fin n)), b ∈ u ∧
      sigma.iter k root = l ++ ((a :: u) ++ [a]) ++ r := by
  obtain ⟨t,h⟩ := sigma.iter_mem_of_isPrimitive (sigma.irredPisot_isPrimitive hp)
  have two (c : Fin n) : ∃ i j v, sigma.iter t c = i::j::v := by
    have ha := h a c
    have hb := h b c
    cases ec : sigma.iter t c with
    | nil => simp [ec] at ha
    | cons i rest =>
      cases rest with
      | nil =>
        simp [ec] at ha hb
        exact (ne (ha.trans hb.symm)).elim
      | cons j v => exact ⟨i,j,v,rfl⟩
  obtain ⟨i,j,v,e⟩ := two root
  obtain ⟨c,d,w,f⟩ := two i
  obtain ⟨g,s,z,q⟩ := two j
  obtain ⟨l,l',hl⟩ := List.append_of_mem (h a c)
  obtain ⟨r',r,hr⟩ := List.append_of_mem (h a g)
  refine ⟨t+t+t,l,l' ++ sigma.iter t d ++ w.flatMap (sigma.iter t) ++ r',
    r ++ sigma.iter t s ++ z.flatMap (sigma.iter t) ++
      (v.flatMap (sigma.iter t)).flatMap (sigma.iter t),?_,?_⟩
  · simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inr (h b d)))
  · rw [sigma.iter_add (t+t) t,sigma.iter_add t t,e]
    simp only [List.flatMap_cons,f,q,List.flatMap_append,hl,hr,
      List.append_assoc,List.cons_append,List.nil_append]

def returnPair (y : List (Fin n)) : Fin n → Lau n :=
  let W := y ++ [a]
  chain (W ++ y) 0 - chain (y ++ W) 0

theorem pair_closed (y : List (Fin n)) : bd (returnPair a y) = 0 := by
  unfold returnPair
  dsimp only
  rw [bd_sub,bd_chain,bd_chain,ab_append (y++[a]),ab_append y (y++[a]),add_comm (ab y)]
  simp

theorem pair_slow {beta : ℝ} {ell : Fin n → ℝ} (hn : 2 ≤ n)
    (pisot : IsPisotPoly sigma.mat.charpoly beta) (det : sigma.mat.det ≠ 0)
    (len : sigma.LengthVec beta ell) (y : List (Fin n)) :
    Slow sigma beta (returnPair a y) := by
  have h0 : sigma.mat.charpoly.coeff 0 ≠ 0 := by
    intro z
    apply det
    rw [Matrix.det_eq_sign_charpoly_coeff,z,mul_zero]
  apply NoRealTrap.every_closed_slow hn pisot _ len _ (pair_closed a y)
  rw [Matrix.charpoly_map]
  exact (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast pisot.1.isPrimitive).mp
    (irreducible_of_pisot pisot h0)

theorem pair_expand (y : List (Fin n)) :
    returnPair a y =
      (Pi.single a (mon (ab y)) + chain y (ab y + Pi.single a 1)) -
      (chain y (ab y) + Pi.single a (mon (ab y + ab y))) := by
  change chain ((y ++ [a]) ++ y) 0 - chain (y ++ (y ++ [a])) 0 = _
  rw [List.append_assoc,chain_append,chain_append y (y++[a]),zero_add,
    add_sub_add_left_eq_sub,chain_append y [a]]
  simp [chain]

theorem paired_evaluation (y : List (Fin n)) (h : (Fin n → ℤ) → ℝ)
    (inv : ∀ v, h (Pi.single a 1 + v) = h v) (c : Fin n) :
    ev h (returnPair a y c) = if c = a then h (ab y) - h (ab y + ab y) else 0 := by
  have t : ev h (chain y (ab y + Pi.single a 1) c) = ev h (chain y (ab y) c) := by
    rw [add_comm,← mon_chain,Pi.smul_apply,smul_eq_mul,ev_mon_mul]
    simp only [inv]
  rw [pair_expand,Pi.sub_apply,Pi.add_apply,Pi.add_apply,ev_sub,ev_add,ev_add,t]
  by_cases e : c = a
  · subst c; simp [ev_mon]; ring
  · simp [e,ev_zero]
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
