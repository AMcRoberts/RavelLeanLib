/- Ravel Project, various models
The compact matrix completion is torsion-free. Stabilize the kernels of
the powers of M on the finite module modulo the proposed torsion order. -/
import Foundations.Substitutions.AdelicSadic.Shift
namespace PisotSpec.AdelicSadic
open Matrix Subst
noncomputable section
variable {d : ℕ} (M : Matrix (Fin d) (Fin d) ℤ)
local notation "Z" => Fin d → ℤ

theorem power_kernel_bound {α : Type} [Finite α] [AddCommGroup α] (f : α →+ α) :
    ∃ N : ℕ, ∀ x : α, (∃ n : ℕ, f^[n] x = 0) → f^[N] x = 0 := by
  classical
  let S := {x : α // ∃ n, f^[n] x = 0}
  let := Fintype.ofFinite S
  choose n hn using fun x : S => x.property
  refine ⟨Finset.univ.sup n,fun x hx => ?_⟩
  let a : S := ⟨x,hx⟩
  obtain ⟨m,e⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f := n) (Finset.mem_univ a))
  rw [e,add_comm,Function.iterate_add_apply,show f^[n a] x = 0 from hn a]
  exact Function.iterate_fixed (map_zero f) _

theorem uniform_division (l : ℕ) (hl : 0 < l) :
    ∃ N : ℕ, ∀ y : Z, (∃ n : ℕ, ∃ z : Z, M^n *ᵥ y = l • z) →
      ∃ w : Z, M^N *ᵥ y = l • w := by
  let : NeZero l := ⟨hl.ne'⟩
  let f := (M.map (Int.castRingHom (ZMod l))).mulVecLin.toAddMonoidHom
  let red (z : Z) := fun i => (z i : ZMod l)
  have ev (n : ℕ) (y : Z) : f^[n] (red y) = red (M^n *ᵥ y) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply',ih,pow_succ',← mulVec_mulVec]
      ext i
      exact (RingHom.map_mulVec (Int.castRingHom (ZMod l)) M (M^n *ᵥ y) i).symm
  obtain ⟨N,hN⟩ := power_kernel_bound f
  refine ⟨N,?_⟩
  rintro y ⟨n,z,hz⟩
  have zero := hN (red y) ⟨n,by rw [ev,hz]; ext i; simp [red,nsmul_eq_mul]⟩
  rw [ev] at zero
  have each (i) : (l:ℤ) ∣ (M^N *ᵥ y) i :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrFun zero i)
  choose w hw using each
  exact ⟨w,by ext i; simpa [nsmul_eq_mul] using hw i⟩

theorem internal_no_torsion (_det : M.det ≠ 0) (l : ℕ) (hl : 0 < l) (x : Internal M)
    (zero : l • x = 0) : x = 0 := by
  obtain ⟨N,hN⟩ := uniform_division M l hl
  apply internal_ext
  intro n
  obtain ⟨z,hz⟩ := (level M (n+N)).mkQ_surjective (read M (n+N) x)
  have e : read M (n+N) (diagonal M z) = read M (n+N) x := hz
  have a : read M (n+N) (diagonal M (l • z)) = 0 := by rw [map_nsmul,map_nsmul,e,← map_nsmul,zero,map_zero]
  rw [read_diag,residue,← LinearMap.mem_ker,Submodule.ker_mkQ,mem_level] at a
  obtain ⟨y,hy⟩ := a
  obtain ⟨w,hw⟩ := hN y ⟨_,z,hy⟩
  rw [pow_add,← mulVec_mulVec,hw,mulVec_smul] at hy
  have eq : M^n *ᵥ w = z := by
    ext i
    have t := congrFun hy i
    simp only [Pi.smul_apply,nsmul_eq_mul] at t
    exact mul_left_cancel₀ (by exact_mod_cast hl.ne' : (l:ℤ) ≠ 0) t
  rw [← agrees_below M (Nat.le_add_right n N) e,map_zero,read_diag,residue,← LinearMap.mem_ker,Submodule.ker_mkQ]
  exact ⟨w,eq⟩

end
end PisotSpec.AdelicSadic
