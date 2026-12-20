/- Ravel Project, various models
The volume law of the `L`-rational quotient tower `D_n = A⁴/K_n`.

Multiplication by `p` carries the depth `n+1` orbit kernel onto the depth `n` kernel
(`kernel_descends`). Its kernel there is the `p`-torsion of `K_{n+1}`. So the
kernel volumes grow by the order of that torsion at each step (`kernel_step`). The
`p`-torsion of `A` has `p⁴` points (`level_one_card`), and that of `A⁴` has `p¹⁶`
(`quad_one_card`). The loss count at a depth is the covolume of the kernel inside the
`p`-torsion (`loss_covolume`). With the exact loss growth `p^{r k}`, the tower degree
`#K_{n+k} / #K_n` equals `p^{(16-r)k}` beyond the stable depth (`tower_volume`).
Over every number field the place-product balance puts the whole degree at the
archimedean and `p`-adic places, with exactly inverse masses (`tower_balance`). The
defect `p^{rk}` against multiplication by `p^k` vanishes exactly when
`uniformFrames` holds. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.CarrierRank
import Foundations.NumberTheory.AdelicGarsia
import Foundations.NumberTheory.AdelicInternalModulus
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open AlgebraicGeometry CategoryTheory Betti
open scoped BigOperators CategoryTheory.MonObj
noncomputable section
attribute [local instance] absoluteGalois
variable {p : ℕ} [Fact p.Prime] (A : Variety) [GrpObj A] [IsProper A.hom]
  [GeometricallyIntegral A.hom]

section Kernel
variable (b : Module.Basis Index ℤ_[p] (Integral A p)) (H : Subgroup Galois)

/-- Multiplication by `p` on `A⁴`. -/
def mulP : Quad A →+ Quad A := p^1 • AddMonoidHom.id (Quad A)

omit [Fact p.Prime] in
theorem mulP_apply (x : Quad A) : mulP (p := p) A x = p^1 • x := rfl

theorem snapshot_descends (n : ℕ) (g : Galois) :
    p^1 • snapshot A b (n+1) g = snapshot A b n g := by
  funext i
  change p^1 • action A g ((b i).val (n+1)) = action A g ((b i).val n)
  rw [← map_nsmul]
  exact congrArg _ (Tate.drop (b i) 1 n)

/-- **Descent of kernels.** Multiplication by `p` maps `K_{n+1}` onto `K_n`. -/
theorem kernel_descends (n : ℕ) :
    (orbitKernel A b H (n+1)).map (mulP (p := p) A) = orbitKernel A b H n := by
  rw [orbitKernel, AddMonoidHom.map_closure, orbitKernel]
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
    exact ⟨g, (snapshot_descends A b n g.val).symm⟩
  · rintro ⟨g, rfl⟩
    exact ⟨_, ⟨g, rfl⟩, snapshot_descends A b n g.val⟩

omit [IsProper A.hom] [GeometricallyIntegral A.hom] in
theorem card_inf_comm (S T : AddSubgroup (Quad A)) :
    Nat.card (S.addSubgroupOf T) = Nat.card (↥(S ⊓ T)) :=
  Nat.card_congr
    { toFun := fun x => ⟨x.1.1, x.2, x.1.2⟩
      invFun := fun y => ⟨⟨y.1, y.2.2⟩, y.2.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- **Volume step.** `#K_{n+1} = #K_n · #(K_{n+1} ∩ A⁴[p])`. -/
theorem kernel_step (n : ℕ) :
    Nat.card (orbitKernel A b H (n+1)) =
      Nat.card (orbitKernel A b H n) *
        Nat.card ↥(torsionQuad (p := p) A 1 ⊓ orbitKernel A b H (n+1)) := by
  let K := orbitKernel A b H (n+1)
  let φ : K →+ Quad A := (mulP (p := p) A).comp K.subtype
  have range : φ.range = orbitKernel A b H n := by
    rw [AddMonoidHom.range_comp, AddSubgroup.range_subtype, kernel_descends]
  have ker : φ.ker = (torsionQuad (p := p) A 1).addSubgroupOf K := rfl
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup φ.ker,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange φ).toEquiv, range, ker,
    card_inf_comm]

end Kernel

section Torsion
variable {A}

omit [Fact p.Prime] in
theorem nsmul_mod {x : Points A} (hx : p • x = 0) (n : ℕ) : n • x = (n % p) • x := by
  conv_lhs => rw [← Nat.mod_add_div n p]
  rw [add_nsmul, mul_comm, mul_nsmul, smul_comm, hx, smul_zero, add_zero]

theorem residue_add (d : FirstLevel A p) (r s : Index → ZMod p) :
    Tate.residueSum d.roots (r + s) =
      Tate.residueSum d.roots r + Tate.residueSum d.roots s := by
  unfold Tate.residueSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.add_apply, ZMod.val_add, ← nsmul_mod (d.killed i), add_nsmul]

theorem residue_killed (d : FirstLevel A p) (r : Index → ZMod p) :
    p • Tate.residueSum d.roots r = 0 := by
  unfold Tate.residueSum
  rw [Finset.smul_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [smul_comm, d.killed i, nsmul_zero]

/-- **The `p`-torsion of `A` has `p⁴` points.** -/
theorem level_one_card (d : FirstLevel A p) :
    Nat.card {x : Points A // p • x = 0} = p^4 := by
  let f : (Index → ZMod p) → {x : Points A // p • x = 0} :=
    fun r => ⟨Tate.residueSum d.roots r, residue_killed d r⟩
  have bij : Function.Bijective f := by
    refine ⟨fun r s e => ?_, fun x => ?_⟩
    · have e' : Tate.residueSum d.roots r = Tate.residueSum d.roots s := congrArg Subtype.val e
      have z : Tate.residueSum d.roots (r - s) = 0 := by
        have := residue_add d (r - s) s
        rw [sub_add_cancel, e'] at this
        exact (add_eq_right.mp this.symm)
      exact sub_eq_zero.mp (d.free _ z)
    · obtain ⟨r, hr⟩ := d.span x.1 x.2
      exact ⟨r, Subtype.ext hr⟩
  rw [← Nat.card_congr (Equiv.ofBijective f bij), Nat.card_fun, Nat.card_zmod]
  simp [Index]

/-- **The `p`-torsion of `A⁴` has `p¹⁶` points.** -/
theorem quad_one_card (d : FirstLevel A p) :
    Nat.card (torsionQuad (p := p) A 1) = p^16 := by
  have e : torsionQuad (p := p) A 1 ≃ (Index → {x : Points A // p • x = 0}) :=
    { toFun := fun x i => ⟨x.1 i, by
        have := congrFun (x.2 : p^1 • x.1 = 0) i
        rwa [pow_one] at this⟩
      invFun := fun y => ⟨fun i => (y i).1, by
        change p^1 • (fun i => (y i).1) = 0
        funext i
        rw [pow_one]
        exact (y i).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_fun, level_one_card d]
  simp [Index, ← pow_mul]

end Torsion

section Tower
variable (d : FirstLevel A p)
local notation "H" => principalFrame A d.basis
local notation "K" => orbitKernel A d.basis (H)

/-- **Loss is covolume.** The loss count at depth `m+1` times the `p`-torsion of
`K_{m+1}` is the whole `p`-torsion `p¹⁶`. -/
theorem loss_covolume (m : ℕ) :
    lossCount A d m 1 * Nat.card ↥(torsionQuad (p := p) A 1 ⊓ (K) (m+1)) = p^16 := by
  let T := torsionQuad (p := p) A 1
  let ψ : T →+ orbitQuotient A d.basis (H) (m+1) :=
    (projectOrbit A d.basis (H) (m+1)).comp T.subtype
  have range : ψ.range = lost A d m 1 := by
    rw [AddMonoidHom.range_comp, AddSubgroup.range_subtype]; rfl
  have ker : ψ.ker = ((K) (m+1)).addSubgroupOf T := by
    ext x
    rw [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf]
    exact project_zero A d.basis (H) (m+1) x.1
  rw [← quad_one_card d, AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup ψ.ker,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange ψ).toEquiv, range, ker,
    card_inf_comm, inf_comm]
  rfl

/-- **The volume law of the tower.** Beyond the stable depth the kernel volumes grow
by exactly `p^{16-r}` per step, where `r` is the loss rank. `r = 0` exactly when
`uniformFrames` holds. -/
theorem tower_volume :
    ∃ M r : ℕ, (r = 0 ↔ uniformFrames A d.basis) ∧ r ≤ 15 ∧
      ∀ n ≥ M, ∀ k, Nat.card ((K) (n+1+k)) = Nat.card ((K) (n+1)) * p^((16-r)*k) := by
  obtain ⟨M, r, iff, -, le, growth, -⟩ := carrier_rank A d
  refine ⟨M, r, iff, le, fun n hn k => ?_⟩
  have torsion (m : ℕ) (hm : M ≤ m) :
      Nat.card ↥(torsionQuad (p := p) A 1 ⊓ (K) (m+1)) = p^(16-r) := by
    have c := loss_covolume A d m
    rw [growth m hm 1, mul_one] at c
    have pos : 0 < p^r := pow_pos (Fact.out : p.Prime).pos r
    rw [show p^16 = p^r * p^(16-r) by rw [← pow_add]; congr 1; omega] at c
    exact Nat.eq_of_mul_eq_mul_left pos c
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show n+1+(k+1) = (n+1+k)+1 by omega, kernel_step, ih,
      torsion (n+1+k) (by omega), Nat.mul_succ, pow_add, mul_assoc]

/-- **Place-product balance of the tower degree.** Over any number field the degree
`p^{(16-r)k}` of `D_{n+1} → D_{n+1+k}` has archimedean mass `deg^{[F:ℚ]}`. Its finite
places carry exactly the inverse mass. -/
theorem tower_balance {F : Type*} [Field F] [NumberField F] (e : ℕ) :
    (∏ w : NumberField.InfinitePlace F, w ((p : F)^e) ^ w.mult) =
        ((p : ℝ)^e) ^ Module.finrank ℚ F ∧
      ∏ᶠ w : NumberField.FinitePlace F, w ((p : F)^e) =
        (((p : ℝ)^e) ^ Module.finrank ℚ F)⁻¹ := by
  have arch : (∏ w : NumberField.InfinitePlace F, w ((p : F)^e) ^ w.mult) =
      ((p : ℝ)^e) ^ Module.finrank ℚ F := by
    simp_rw [map_pow, NumberField.InfinitePlace.map_natCast]
    rw [Finset.prod_pow_eq_pow_sum, NumberField.InfinitePlace.sum_mult_eq]
  refine ⟨arch, ?_⟩
  have nz : (p : F)^e ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have h := adelic_product_formula nz
  rw [arch] at h
  exact eq_inv_of_mul_eq_one_right h

end Tower
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
