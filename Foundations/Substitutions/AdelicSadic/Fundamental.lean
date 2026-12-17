/- Ravel Project, various models
Dan Rust and Claude, Theorem A(3). Each phase has a representative at
rank zero. Uniqueness follows by walking the height tiling in unit rank steps. -/
import Foundations.Substitutions.AdelicSadic.Exchange
namespace PisotSpec.AdelicSadic.SadicGeomContext
open Matrix MeasureTheory Filter Topology Subst
noncomputable section
attribute [local instance] discrete_residue
variable {d : ℕ} [NeZero d] {F : Family d} (ctx : SadicGeomContext d F)
local notation "E" => Ambient F.mat
local notation "Z" => Fin d → ℤ
local notation "law" => adelicVolume F.mat F.nonsingular

def indexSum (z : Z) := ∑ i, z i
def placed (σ : ℕ → F.ι) (x : E) (a : Z) (i : Fin d) :=
  x - ctx.liftAddress a ∈ ctx.subtile σ i

theorem next (σ : ℕ → F.ι) (x : E) (a : Z) (i : Fin d) (p : ctx.placed σ x a i) :
    ∃ j, ctx.placed σ x (a-Pi.single i 1) j := by
  have h : x - ctx.liftAddress a + ctx.tick i ∈ ctx.moved σ :=
    Set.mem_iUnion.mpr ⟨i,_,p,rfl⟩
  rw [ctx.exchange] at h
  obtain ⟨j,t⟩ := Set.mem_iUnion.mp h
  refine ⟨j,?_⟩
  rw [placed,ctx.lift_sub,sub_sub_eq_add_sub,add_sub_right_comm]
  exact t

theorem prev (σ : ℕ → F.ι) (x : E) (a : Z) (i : Fin d) (p : ctx.placed σ x a i) :
    ∃ j, ctx.placed σ x (a+Pi.single j 1) j := by
  have h : x - ctx.liftAddress a ∈ ctx.region σ := Set.mem_iUnion.mpr ⟨i,p⟩
  rw [← ctx.exchange] at h
  obtain ⟨j,y,t,e⟩ := Set.mem_iUnion.mp h
  refine ⟨j,?_⟩
  rw [placed,ctx.lift_add,← sub_sub,← e]
  simpa [tick] using t

omit [NeZero d] in
theorem rank_up (a : Z) (i : Fin d) : indexSum (a+Pi.single i 1) = indexSum a + 1 := by
  simp [indexSum,Finset.sum_add_distrib,Pi.single_apply]

omit [NeZero d] in
theorem rank_down (a : Z) (i : Fin d) : indexSum (a-Pi.single i 1) = indexSum a - 1 := by
  simp [indexSum,Finset.sum_sub_distrib,Pi.single_apply]

theorem height_down (a : Z) (i : Fin d) :
    psi ctx.v (a-Pi.single i 1) = psi ctx.v a - ctx.v i := by
  rw [psi_sub]; simp [psi,Pi.single_apply]

theorem walk (σ : ℕ → F.ι) (x : E) (a : Z) (i : Fin d) (p : ctx.placed σ x a i) (r : ℤ) :
    ∃ z j, ctx.placed σ x z j ∧ indexSum z = r := by
  suffices ∀ k : ℕ, ∀ z j, ctx.placed σ x z j → |indexSum z-r| ≤ (k:ℤ) →
      ∃ w l, ctx.placed σ x w l ∧ indexSum w = r by
    exact this (indexSum a-r).natAbs a i p (by simp)
  intro k
  induction k with
  | zero =>
    intro z j h hz
    rw [abs_le] at hz
    exact ⟨z,j,h,by omega⟩
  | succ k ih =>
    intro z j h hz
    rw [abs_le] at hz
    rcases lt_trichotomy (indexSum z) r with t|t|t
    · obtain ⟨l,q⟩ := ctx.prev σ x z j h
      exact ih _ _ q (by rw [rank_up,abs_le]; omega)
    · exact ⟨z,j,h,t⟩
    · obtain ⟨l,q⟩ := ctx.next σ x z j h
      exact ih _ _ q (by rw [rank_down,abs_le]; omega)

theorem all_ranks (σ : ℕ → F.ι) (x : E) (hx : psiR ctx.v x.1 = 0) (r : ℤ) :
    ∃ z j, ctx.placed σ x z j ∧ indexSum z = r := by
  obtain ⟨z,j,_,h⟩ := ctx.covering σ 0 x hx
  exact ctx.walk σ x z j h r

def regular (σ : ℕ → F.ι) (x : E) : Prop :=
  ∀ h : ℝ, ∃! p, ctx.coversAt σ h x p

theorem meet_lower (σ : ℕ → F.ι) (x : E) (reg : ctx.regular σ x)
    (z : Z) (j : Fin d) (hz : ctx.placed σ x z j) (a : Z) (i : Fin d)
    (ha : ctx.placed σ x a i) (le : psi ctx.v z ≤ psi ctx.v a) :
    indexSum z ≤ indexSum a ∧ (indexSum z = indexSum a → (z,j) = (a,i)) := by
  obtain ⟨m,_,hm⟩ := Finset.exists_min_image Finset.univ ctx.v Finset.univ_nonempty
  have pos := ctx.hv_pos m
  obtain ⟨N,hN⟩ := exists_nat_gt ((psi ctx.v a - psi ctx.v z)/ctx.v m)
  rw [div_lt_iff₀ pos] at hN
  have aux (k : ℕ) (w : Z) (l : Fin d) (hw : ctx.placed σ x w l)
      (hlo : psi ctx.v z ≤ psi ctx.v w)
      (hhi : psi ctx.v w - psi ctx.v z < k*ctx.v m) :
      indexSum z ≤ indexSum w ∧ (indexSum z = indexSum w → (z,j) = (w,l)) := by
    induction k generalizing w l with
    | zero => simp at hhi; linarith
    | succ k ih =>
      by_cases t : psi ctx.v w < psi ctx.v z + ctx.v l
      · have q := (reg (psi ctx.v z)).unique (y₁ := (z,j)) (y₂ := (w,l))
          ⟨⟨le_rfl,lt_add_of_pos_right _ (ctx.hv_pos j)⟩,hz⟩ ⟨⟨hlo,t⟩,hw⟩
        exact ⟨le_of_eq (congrArg (fun p => indexSum p.1) q),fun _ => q⟩
      · obtain ⟨b,hb⟩ := ctx.next σ x w l hw
        push_cast at hhi
        have q := (ih _ _ hb (by rw [height_down]; linarith)
          (by rw [height_down]; linarith [hm l (Finset.mem_univ l)])).1
        rw [rank_down] at q
        exact ⟨by omega,fun _ => by omega⟩
  exact aux N a i ha le hN

theorem rank_unique (σ : ℕ → F.ι) {x : E} (reg : ctx.regular σ x)
    {a b : Z} {i j : Fin d} (ha : ctx.placed σ x a i) (hb : ctx.placed σ x b j)
    (e : indexSum a = indexSum b) : (a,i) = (b,j) := by
  rcases le_total (psi ctx.v a) (psi ctx.v b) with l|l
  · exact (ctx.meet_lower σ x reg a i ha b j hb l).2 e
  · exact ((ctx.meet_lower σ x reg b j hb a i ha l).2 e.symm).symm

theorem fundamental (hd : 2 ≤ d) (hv : ctx.v = F.ell) (σ : ℕ → F.ι) :
    (∀ x : E, psiR ctx.v x.1 = 0 → ∃ z : Z, indexSum z = 0 ∧ x - ctx.liftAddress z ∈ ctx.region σ) ∧
    (∀ᵐ x ∂(law), ∀ r : ℤ, ∃! p : (Z) × Fin d,
      ctx.placed σ (ctx.phase x) p.1 p.2 ∧ indexSum p.1 = r) := by
  constructor
  · intro x h
    obtain ⟨z,i,p,e⟩ := ctx.all_ranks σ x h 0
    exact ⟨z,e,Set.mem_iUnion.mpr ⟨i,p⟩⟩
  · filter_upwards [ctx.unique_ae hd hv σ] with x reg
    intro r
    obtain ⟨z,i,p,e⟩ := ctx.all_ranks σ _ (ctx.phase_plane x) r
    refine ⟨(z,i),⟨p,e⟩,?_⟩
    rintro ⟨w,j⟩ ⟨q,g⟩
    exact ctx.rank_unique σ reg q p (g.trans e.symm)
end
end PisotSpec.AdelicSadic.SadicGeomContext
