/- Ravel Project, various models
Lift a double covering. Equality of finite residues forces an integral
parent vector. No inverse matrix on the integer lattice is used. -/
import Foundations.Substitutions.AdelicSadic.Contact
namespace PisotSpec.AdelicSadic.SadicGeomContext
open Matrix Subst
noncomputable section
attribute [local instance] discrete_residue
variable {d : ℕ} [NeZero d] {F : Family d} (ctx : SadicGeomContext d F)
local notation "E" => Ambient F.mat
local notation "Z" => Fin d → ℤ

theorem lift_divide (n : ℕ) (z : Z) (x : E) (e : ctx.liftAddress z = expand F.mat n x) :
    ∃ y : Z, F.mat^n *ᵥ y = z ∧ ctx.liftAddress y = x := by
  have ht : diagonal F.mat z = act F.mat n x.2 := congrArg Prod.snd e
  have a := (act_range F.mat F.nonsingular n (diagonal F.mat z)).mp ⟨_,ht.symm⟩
  rw [read_diag,residue,← LinearMap.mem_ker,Submodule.ker_mkQ,mem_level] at a
  obtain ⟨y,rfl⟩ := a
  exact ⟨y,rfl,(expand_embedding F.mat F.nonsingular n).injective
    ((ctx.lift_matrix n y).symm.trans e)⟩

theorem block_lengths (σ : ℕ → F.ι) (n : ℕ) :
    (wordBlock F σ n).LengthVec (F.beta^n) ctx.v := by
  have e : F.block (SAdicCommonMatrix.segment σ 0 n) = wordBlock F σ n := by
    cases h : F.block (SAdicCommonMatrix.segment σ 0 n) with
    | mk w => exact congrArg Subst.mk (show w = _ by simpa [h] using segment_eq F σ 0 n)
  have m := F.block_mat (SAdicCommonMatrix.segment σ 0 n)
  rw [e,show (SAdicCommonMatrix.segment σ 0 n).length = n by simp [SAdicCommonMatrix.segment]] at m
  refine ⟨ctx.hv_pos,fun i => ?_⟩
  rw [m,mul_comm]
  have h := ctx.height_power n (Pi.single i 1)
  simpa [psi,Matrix.mulVec,dotProduct,Pi.single_apply] using h.symm

omit [NeZero d] in
theorem step_position {w p : List (Fin d)} {a : Fin d} (h : p ++ [a] <+: w) :
    ∃ j : ℕ, ∃ hj : j < w.length, w[j] = a ∧ w.take j = p := by
  have l := h.length_le
  simp only [List.length_append,List.length_singleton] at l
  have hj : p.length < w.length := by omega
  have e := List.prefix_iff_eq_take.mp h
  rw [List.length_append,List.length_singleton,List.take_succ_eq_append_getElem hj] at e
  exact ⟨p.length,hj,(List.append_inj_right e (by rw [List.length_take,min_eq_left hj.le])
    |> List.singleton_inj.mp).symm,(List.append_inj_left e (by simp [hj.le])).symm⟩

def piece (σ : ℕ → F.ι) (n : ℕ) (o : Contact d) (j : ℕ) :=
  ctx.branch n ((segWord F σ 0 n o.1).take j) ''
    ctx.meet (fun k => σ (n+k)) o

def childGeom (σ : ℕ → F.ι) (n : ℕ) (o : Contact d) (j k : ℕ) :=
  (wordBlock F σ n).childAt (F.beta^n) ctx.v (geom ctx.v o) j k

theorem lift_contact (σ : ℕ → F.ι) (n : ℕ) (o : Contact d) (ho : o ∈ ctx.contacts)
    (x : E) (hx : x ∈ ctx.meet σ o) :
    ∃ p ∈ ctx.contacts, ∃ j ∈ Finset.range (segWord F σ 0 n p.1).length,
      ∃ k ∈ Finset.range (segWord F σ 0 n p.2.1).length,
        ctx.childGeom σ n p j k = geom ctx.v o ∧ x ∈ ctx.piece σ n p j := by
  classical
  rcases o with ⟨i,l,z⟩
  obtain ⟨hov,hnc,_⟩ := ctx.mem_contacts.mp ho
  obtain ⟨h₁,h₂⟩ := hx
  rw [ctx.set_equation σ n] at h₁ h₂
  obtain ⟨⟨⟨a,u⟩,hu⟩,y,hy,ey⟩ := Set.mem_iUnion.mp h₁
  obtain ⟨⟨⟨b,v⟩,hv⟩,w,hw,ew⟩ := Set.mem_iUnion.mp h₂
  change ctx.branch n u y = x at ey
  change ctx.branch n v w = x + ctx.liftAddress z at ew
  have div : ctx.liftAddress (z + ab u - ab v) = expand F.mat n (w-y) := by
    rw [ctx.lift_sub,ctx.lift_add,show expand F.mat n (w-y) =
        expand F.mat n w - expand F.mat n y from Prod.ext
          (map_sub (Matrix.toLin' (realPower F.mat n)) w.1 y.1) (map_sub (act F.mat n) w.2 y.2)]
    unfold branch at ew ey
    rw [show expand F.mat n w = _ from eq_sub_of_add_eq ew,
        show expand F.mat n y = _ from eq_sub_of_add_eq ey]
    abel
  obtain ⟨r,hr,lr⟩ := ctx.lift_divide n _ _ div
  let p : Contact d := (a,b,r)
  have mem : y ∈ ctx.meet (fun k => σ (n+k)) p := ⟨hy,by
    change y + ctx.liftAddress r ∈ _
    rwa [lr,add_sub_cancel]⟩
  obtain ⟨j,hj,ej,tj⟩ := step_position (w := segWord F σ 0 n a) (p := u) (a := i) hu
  obtain ⟨k,hk,ek,tk⟩ := step_position (w := segWord F σ 0 n b) (p := v) (a := l) hv
  have off : psi ctx.v z = F.beta^n * psi ctx.v r + pos ctx.v (segWord F σ 0 n b) k -
        pos ctx.v (segWord F σ 0 n a) j := by
    have h := ctx.height_power n r
    rw [hr,psi_sub,psi_add,psi_ab_eq_sum,psi_ab_eq_sum] at h
    rw [pos,pos,tj,tk]; linarith
  have child : (wordBlock F σ n).IsChild (F.beta^n) ctx.v (geom ctx.v p) (geom ctx.v (i,l,z)) :=
    ⟨j,k,hj,hk,Prod.ext ej.symm (Prod.ext ek.symm off),hov⟩
  have po : IsOverlap ctx.v (geom ctx.v p) := by
    have l₁ := (wordBlock F σ n).img_tile_bounds (ctx.block_lengths σ n) a j hj
    have l₂ := (wordBlock F σ n).img_tile_bounds (ctx.block_lengths σ n) b k hk
    have posβ := pow_pos ctx.hβ_pos n
    constructor <;> apply lt_of_mul_lt_mul_left _ posβ.le <;>
      simp only [geom,p,IsOverlap,wordBlock,ej,ek] at l₁ l₂ hov ⊢ <;> nlinarith
  have pn : ¬ coincident (geom ctx.v p) :=
    fun h => hnc (OverlapCoincidence.child_coincident (ctx.block_lengths σ n) h child)
  refine ⟨p,ctx.mem_contacts.mpr ⟨po,pn,_,y,mem⟩,j,Finset.mem_range.mpr hj,
    k,Finset.mem_range.mpr hk,?_,?_⟩
  · simp only [childGeom,geom,p,wordBlock,childAt,List.getD_eq_getElem _ _ hj,
      List.getD_eq_getElem _ _ hk,ej,ek,off]
  · exact ⟨y,mem,by change ctx.branch n ((segWord F σ 0 n a).take j) y = x; rwa [tj]⟩
end
end PisotSpec.AdelicSadic.SadicGeomContext
