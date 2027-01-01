import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicLevel

namespace Foundations.NumberTheory.AbelianSurfaces.CyclicCut
open LocalHecke Matrix PointCounts.GlobalGLn PointCounts.GLOrbitTransport
open NumberField RamanujanBound.Statement
open scoped Classical NumberField.AdeleRing
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable (w : LocalHecke.Prime) {n : ℕ} [NeZero n]
local notation "O" => (LocalInt w)
local notation "K" => LocalField w
local notation "π" => localPiInt w
local notation "ι" => algebraMap O K
local notation "Mat" => Matrix (Fin n) (Fin n) O
local notation "Ext" => Matrix (Fin n) (Fin n) K

omit [NeZero n] in
theorem crossing_entry (b : glB w n) (i j : Fin n) (c : O) (k : ℕ)
    (hi : k ≤ i.val) (hj : j.val < k) :
    ∃ x : Fin n → Fin n → K,
      (unipotent k x).val * b.val.val =
      b.val.val * liftMat w (1 + π^2 • Matrix.single j i c) := by
  let E : Ext := liftMat w (π^2 • Matrix.single j i c)
  let x := b.val.val * E * b.val.inv
  have entry : E = Matrix.single j i (ι (π^2 * c)) := by
    apply Matrix.ext
    intro r s
    change ι (π^2 * Matrix.single j i c r s) = _
    by_cases a : j = r <;> by_cases d : i = s <;> simp [Matrix.single,a,d]
  have supported (r s : Fin n) (out : ¬(r.val < k ∧ k ≤ s.val)) : x r s = 0 := by
    unfold x
    rw [entry,Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro l _
    by_cases h : l = i
    · subst l
      rw [Matrix.mul_single_apply_same]
      by_cases left : j < r
      · rw [b.property _ _ left,zero_mul,zero_mul]
      have right : s < i := by
        by_contra no
        exact out ⟨by omega, by omega⟩
      rw [show b.val.inv i s = 0 from ((glB w n).inv_mem b.property) _ _ right,mul_zero]
    rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ h,zero_mul]
  refine ⟨x,?_⟩
  have uv : (unipotent k x).val = (1:Ext) + x := by
    apply congrArg (fun m : Ext => 1+m)
    apply Matrix.ext
    intro r s
    change (if r.val < k ∧ k ≤ s.val then x r s else 0) = x r s
    split
    · rfl
    · rename_i no
      exact (supported r s no).symm
  rw [uv,add_mul,one_mul,map_add,map_one,mul_add,mul_one]
  exact congrArg (b.val.val + ·) (by
    unfold x
    rw [Matrix.mul_assoc _ b.val.inv,b.val.inv_val,Matrix.mul_one]
    )

theorem local_move (g : LocalGL w n) (k : ℕ) (lo : 0 < k) (hi : k < n) :
    ∃ (x : Fin n → Fin n → K) (y : glK w n) (Y : Mat),
      y.val.val = liftMat w (1 + π^2 • Y) ∧ sign w Y ≠ 1 ∧ unipotent k x * g = g * y.val := by
  obtain ⟨b,d,eq⟩ := iwasawaGL w n g
  let h := integral w d
  obtain ⟨i,j,c,li,lj,nz⟩ := crossing w h k lo hi
  let E : Mat := Matrix.single j i c
  let Y := h.inv * E * h.val
  have sq : Y * Y = 0 := by
    have nil : E*E = 0 := Matrix.single_mul_single_of_ne _ _ _ _ (by omega) _
    unfold Y
    rw [Matrix.mul_assoc _ h.val,← Matrix.mul_assoc h.val,← Matrix.mul_assoc h.val,
      h.val_inv,Matrix.one_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ E E,nil,Matrix.mul_zero,
      Matrix.zero_mul]
  let Z := π^2 • Y
  have zz : Z*Z = 0 := by
    rw [show Z = π^2 • Y from rfl,Matrix.smul_mul,Matrix.mul_smul,sq,smul_zero,smul_zero]
  let a : Matˣ := ⟨1+Z,1-Z,by rw [add_mul,one_mul,mul_sub,mul_one,zz,sub_zero,sub_add_cancel],
    by rw [sub_mul,one_mul,mul_add,mul_one,zz,add_zero,add_sub_cancel_right]⟩
  let y := Units.map (liftMat w).toMonoidHom a
  have mem : y ∈ glK w n := ⟨fun r s => (a.val r s).property,fun r s => (a.inv r s).property⟩
  obtain ⟨x,hx⟩ := crossing_entry w b i j c k li lj
  refine ⟨x,⟨y,mem⟩,Y,rfl,nz,?_⟩
  have slide : (1+π^2 • E)*h.val = h.val*(1+Z) := by
    unfold Z Y
    rw [add_mul,one_mul,mul_add,mul_one,Matrix.smul_mul,Matrix.mul_smul,
      ← Matrix.mul_assoc h.val,← Matrix.mul_assoc h.val,h.val_inv,Matrix.one_mul]
  rw [eq]
  apply Units.ext
  simp only [Units.val_mul]
  rw [← Matrix.mul_assoc,hx,Matrix.mul_assoc,Matrix.mul_assoc]
  exact congrArg (b.val.val * ·) (by
    have m := congrArg (liftMat w) slide
    rw [map_mul,map_mul] at m
    exact m)

#print axioms local_move
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut
