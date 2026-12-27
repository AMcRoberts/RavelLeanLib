/- Ravel Project, various models
Possible simultaneous contacts across all directive sequences. The sign
of the physical offset is fixed by the order of the internal difference. -/
import Foundations.Substitutions.AdelicSadic.Prism
import Foundations.Substitutions.Dynamics.TrapSwapRank
namespace PisotSpec.AdelicSadic
open Matrix Subst
noncomputable section
attribute [local instance] discrete_residue
variable {d : ℕ} [NeZero d] {F : Family d}
abbrev Contact (d : ℕ) := Fin d × Fin d × (Fin d → ℤ)
def geom (v : Fin d → ℝ) (o : Contact d) : Overlap d := (o.1,o.2.1,psi v o.2.2)
namespace SadicGeomContext
variable (ctx : SadicGeomContext d F)
local notation "E" => Ambient F.mat
local notation "Z" => Fin d → ℤ

theorem geom_inj : Function.Injective (geom ctx.v) := by
  let s := Classical.arbitrary F.ι
  have hp : IsPisotPoly (F.subst s).mat.charpoly F.beta := by rw [F.same_mat]; exact F.pisot
  have hl : (F.subst s).LengthVec F.beta ctx.v :=
    ⟨ctx.hv_pos,fun j => by rw [F.same_mat,mul_comm,ctx.hv_left]⟩
  have hi : (F.subst s).InvertiblePisot := ⟨by rw [F.same_mat]; exact F.nonsingular,F.beta,hp⟩
  rintro ⟨i,j,x⟩ ⟨a,b,y⟩ e
  change (i,j,psi ctx.v x) = (a,b,psi ctx.v y) at e
  obtain ⟨rfl,rfl,t⟩ := Prod.mk.inj e |>.imp_right Prod.mk.inj
  have xy : x = y := sub_eq_zero.mp ((F.subst s).lam_injective_of_invertiblePisot hi hp hl _
    (show psi ctx.v (x-y) = 0 by rw [psi_sub,t,sub_self]))
  rw [xy]

theorem lift_sub (x y : Z) : ctx.liftAddress (x-y) = ctx.liftAddress x - ctx.liftAddress y :=
  eq_sub_of_add_eq (by rw [← ctx.lift_add,sub_add_cancel])

theorem lift_zero : ctx.liftAddress 0 = 0 :=
  add_left_cancel ((ctx.lift_add 0 0).symm.trans (by simp))

theorem lift_neg (x : Z) : ctx.liftAddress (-x) = -ctx.liftAddress x := by
  simpa [ctx.lift_zero] using ctx.lift_sub 0 x

def meet (σ : ℕ → F.ι) (o : Contact d) : Set (E) :=
  {x | x ∈ ctx.subtile σ o.1 ∧ x + ctx.liftAddress o.2.2 ∈ ctx.subtile σ o.2.1}

theorem meet_compact (σ : ℕ → F.ι) (o : Contact d) : IsCompact (ctx.meet σ o) :=
  (ctx.compact_subtile σ o.1).inter_right
    ((ctx.compact_subtile σ o.2.1).isClosed.preimage (continuous_id.add continuous_const))

def possible : Set (Contact d) :=
  {o | IsOverlap ctx.v (geom ctx.v o) ∧ ¬ coincident (geom ctx.v o) ∧
    ∃ σ : ℕ → F.ι, (ctx.meet σ o).Nonempty}

theorem possible_finite : ctx.possible.Finite := by
  let S := (Prod.fst '' (ctx.nearby 0 0 (ctx.radius+ctx.radius)))
  have fs : S.Finite := (ctx.finite_nearby 0 0 _).image _
  apply (Set.finite_univ.prod (Set.finite_univ.prod
    (fs.union (fs.image (fun z : Z => -z))))).subset
  rintro ⟨i,j,z⟩ ⟨ov,_,σ,x,hx,hy⟩
  have a := (ctx.subtile_bound σ i hx).1
  have b : ctx.normH (x.1 + (ctx.liftAddress z).1) ≤ ctx.radius :=
    (ctx.subtile_bound σ j hy).1
  have t : ctx.normH ((ctx.liftAddress z).1) ≤ ctx.radius+ctx.radius := by
    have q := ctx.hnorm_add (x.1 + (ctx.liftAddress z).1) (-x.1)
    rw [add_comm x.1,add_assoc,add_neg_cancel,add_zero,ctx.hnorm_neg] at q
    exact q.trans (add_le_add (by rwa [add_comm]) a)
  refine ⟨Set.mem_univ _,Set.mem_univ _,?_⟩
  change z ∈ S ∪ (fun w : Z => -w) '' S
  change psi ctx.v z < ctx.v i ∧ -ctx.v j < psi ctx.v z at ov
  rcases le_total 0 (psi ctx.v z) with h|h
  · exact Or.inl ⟨(z,i),⟨⟨h,by simpa using ov.1⟩,by simpa using t⟩,rfl⟩
  · have u : psi ctx.v (-z) = -psi ctx.v z := by simp [psi,Finset.sum_neg_distrib]
    exact Or.inr ⟨-z,⟨(-z,j),⟨⟨by rw [u]; linarith,by rw [u]; linarith⟩,
      by simpa [ctx.lift_neg,ctx.hnorm_neg] using t⟩,rfl⟩,neg_neg z⟩

def contacts := ctx.possible_finite.toFinset

theorem mem_contacts {o : Contact d} : o ∈ ctx.contacts ↔ o ∈ ctx.possible :=
  ctx.possible_finite.mem_toFinset

end SadicGeomContext

omit [NeZero d] in
theorem segment_eq (F : Family d) (σ : ℕ → F.ι) (m k : ℕ) :
    (F.block (SAdicCommonMatrix.segment σ m k)).img = segWord F σ m k := by
  induction k generalizing m with
  | zero => funext a; simp [Family.block,SAdicCommonMatrix.segment,SAdicCommonMatrix.product,segWord]
  | succ k ih =>
    have e : SAdicCommonMatrix.segment σ m (k+1) =
        σ m :: SAdicCommonMatrix.segment σ (m+1) k := by
      rw [SAdicCommonMatrix.segment,List.ofFn_succ]
      simp only [SAdicCommonMatrix.segment,Fin.val_zero,add_zero,Fin.val_succ]
      congr 2; funext i; congr 1; omega
    funext a
    rw [e,segWord]
    change ((F.block (SAdicCommonMatrix.segment σ (m+1) k)).img a).flatMap (F.subst (σ m)).img = _
    rw [ih]
    simp [iter]

def wordBlock (F : Family d) (σ : ℕ → F.ι) (n : ℕ) : Subst d := ⟨segWord F σ 0 n⟩

theorem word_length (F : Family d) (σ : ℕ → F.ι) (n : ℕ) :
    (wordBlock F σ n).LengthVec (F.beta^n) F.ell := by
  have t := F.block_length (SAdicCommonMatrix.segment σ 0 n)
  have eq : F.block (SAdicCommonMatrix.segment σ 0 n) = wordBlock F σ n := by
    cases h : F.block (SAdicCommonMatrix.segment σ 0 n) with
    | mk w => exact congrArg Subst.mk (show w = _ by simpa [h] using segment_eq F σ 0 n)
  rw [eq,show (SAdicCommonMatrix.segment σ 0 n).length = n by simp [SAdicCommonMatrix.segment]] at t
  exact t
end
end PisotSpec.AdelicSadic
