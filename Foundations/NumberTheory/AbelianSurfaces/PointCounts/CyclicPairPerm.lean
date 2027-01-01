import Foundations.NumberTheory.AbelianSurfaces.PointCounts.CyclicFamilyLaws

namespace Foundations.NumberTheory.AbelianSurfaces.CyclicCut
open LocalHecke Matrix PointCounts.GlobalGLn PointCounts.GLOrbitTransport
open PointCounts.GlobalGLn.Challenge ATG ATG.Phase Scalar.Places Scalar.Betti
open NumberField RamanujanBound.Statement Foundations.Logic.Survival
open scoped Classical NumberField.AdeleRing
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
variable {n : ℕ} [NeZero n] (w : LocalHecke.Prime) {S : Finset LocalHecke.Prime}
local notation "Rows" => HeckeConstraint n S
local notation "G" => GL (Fin n) 𝔸[ℚ]
local notation "Steps" => List (CentralStep n S)
local notation "Addr" => Address n S
open Filter Topology
open private archEmbed arch_archEmbed finite_archEmbed finiteEmbed finite_finiteEmbed
  arch_finiteEmbed finiteEmbed_mul continuous_archEmbed continuous_finiteEmbed
  from Foundations.NumberTheory.AbelianSurfaces.PointCounts.GLOrbitTransport

local notation "K" => integralLevelGL n


open private secondCountableAdele from Foundations.NumberTheory.AbelianSurfaces.PointCounts.GLOrbitTransport
namespace Individual
local notation "P" => LocalHecke.Prime
local notation "Γ" => GL (Fin n) ℤ

abbrev DoublePerm (r t : Rows) :=
  Equiv.Perm r.Sheet × Equiv.Perm (r.Sheet × t.Sheet)

def Permitted (F : Finset P) (r t : Rows) (σ : DoublePerm r t) :=
  ∀ c : Sites n, ∃ d : Sites n, Protect w S F c d ∧
    ∀ x : List Addr, (primes x).Nodup → (primes x).toFinset ⊆ F → ∀ ts : List Rows,
      (∀ s : r.Sheet, (word ts (stage w d)).val (endAtPath x * point r s) =
        (word ts (stage w c)).val (endAtPath x * point r (σ.1 s))) ∧
      ∀ b : r.Sheet × t.Sheet,
        (word ts (stage w d)).val (endAtPath x * point r b.1 * point t b.2) =
        (word ts (stage w c)).val (endAtPath x * point r (σ.2 b).1 * point t (σ.2 b).2)

theorem perm_one (F : Finset P) (r t : Rows) : Permitted w F r t 1 :=
  fun c => ⟨c,fun _ _ _ _ => rfl,fun _ _ _ _ => ⟨fun _ => rfl,fun _ => rfl⟩⟩

theorem perm_mul {F : Finset P} {r t : Rows} {σ τ : DoublePerm r t}
    (h : Permitted w F r t σ) (k : Permitted w F r t τ) : Permitted w F r t (σ*τ) := by
  intro c
  obtain ⟨b,first,u⟩ := h c
  obtain ⟨d,second,v⟩ := k b
  refine ⟨d,fun x nd sub ts => (second x nd sub ts).trans (first x nd sub ts),?_⟩
  intro x nd sub ts
  exact ⟨fun s => ((v x nd sub ts).1 s).trans ((u x nd sub ts).1 (τ.1 s)),
    fun a => ((v x nd sub ts).2 a).trans ((u x nd sub ts).2 (τ.2 a))⟩

omit [NeZero n] in
theorem shift_column (p : P) (X : LocalGL p n) (l : glK p n) (a : Sheets (glK p n) X) :
    ∃ b : glK p n, l.val * (a.out.val * X) = (l • a).out.val * X * b.val := by
  have eq : l • a = QuotientGroup.mk (l * a.out) :=
    congrArg (fun t : Sheets (glK p n) X => l • t) (Quotient.out_eq' a).symm
  have mem : ((l • a).out.val * X)⁻¹ * (l.val * (a.out.val * X)) ∈ glK p n := by
    rw [eq,← mul_assoc l.val]
    exact QuotientGroup.eq.mp (column_eq _ _ (l * a.out))
  exact ⟨⟨_,mem⟩,(mul_inv_cancel_left _ _).symm⟩

theorem pair_perm (hw : w ∈ S) (r t : Rows) (same : r.p = t.p)
    (F : Finset P) (away : r.p ∉ F) (g : Γ) (fix : Fixes F g) (dg : deep w g) :
    ∃ σ : DoublePerm r t, Permitted w F r t σ ∧ σ.1 = perm r g ∧
      ∀ (s : r.Sheet) (l : glK r.p n),
        (intAt r.p n g).val * (s.out.val * glHecke r.p n r.j) =
          (s.out.val * glHecke r.p n r.j) * l.val →
        ∀ a : t.Sheet, ∀ b : t.Sheet,
          (∃ k : glK r.p n, matrixAt r.p l.val * point t a = point t b * matrixAt r.p k.val) →
          σ.2 (s,a) = (s,b) := by
  obtain ⟨p,hp,π,hπ,d,ld,hd,z⟩ := r
  obtain ⟨q,hq,τ,hτ,e,le,he,y⟩ := t
  change p = q at same
  subst q
  let X := glHecke p n d
  let Y := glHecke p n e
  let A := Sheets (glK p n) X
  let B := Sheets (glK p n) Y
  let u := intAt p n g
  let f := MulAction.toPermHom (glK p n) A u
  choose l hl using fun s : A => shift_column p X u s
  let h : Equiv.Perm (A × B) :=
    { toFun := fun b => (f b.1, l b.1 • b.2)
      invFun := fun b => (f.symm b.1, (l (f.symm b.1))⁻¹ • b.2)
      left_inv := by rintro ⟨i,j⟩; simp
      right_inv := by rintro ⟨i,j⟩; simp }
  refine ⟨(f,h),?_,rfl,?_⟩
  · intro c
    refine ⟨rotateSites g c,safe_rotation w hw g dg c F fix,?_⟩
    intro x nd sub ts
    have fresh : p ∉ primes x := fun h => away (sub (List.mem_toFinset.mpr h))
    have prior : Fixes (primes x).toFinset g := fun v h => fix v (sub h)
    refine ⟨fun s => rotate_block w p hw hp g dg _ _ _ (hl s) x nd fresh prior ts c,?_⟩
    rintro ⟨s,a⟩
    obtain ⟨k,hk⟩ := shift_column p Y (l s) a
    let b : B := l s • a
    let M := s.out.val * X
    let N := (f s).out.val * X
    have eq : u.val * (M * (a.out.val * Y)) = N * (b.out.val * Y) * k.val := by
      rw [← mul_assoc,show u.val * M = N * (l s).val from hl s,mul_assoc,
        show (l s).val * (a.out.val * Y) = b.out.val * Y * k.val from hk,← mul_assoc]
    change (word ts (stage w (rotateSites g c))).val (endAtPath x * matrixAt p M * matrixAt p (a.out.val * Y)) =
      (word ts (stage w c)).val (endAtPath x * matrixAt p N * matrixAt p (b.out.val * Y))
    rw [mul_assoc,mul_assoc (endAtPath x) (matrixAt p N),← map_mul,← map_mul]
    exact rotate_block w p hw hp g dg _ _ k eq x nd fresh prior ts c
  intro s m first a b hit
  have unique (Z : LocalGL p n) (i j : Sheets (glK p n) Z) (v k : glK p n)
      (eq : i.out.val * Z * v.val = j.out.val * Z * k.val) : i = j := by
    apply column_injective (glK p n) Z
    apply QuotientGroup.eq.mpr
    change (i.out.val * Z)⁻¹ * (j.out.val * Z) ∈ glK p n
    have ident : (i.out.val * Z)⁻¹ * (j.out.val * Z) = v.val * k.val⁻¹ :=
      inv_mul_eq_iff_eq_mul.mpr (by rw [← mul_assoc,eq,mul_inv_cancel_right])
    rw [ident]
    exact (glK p n).mul_mem v.property ((glK p n).inv_mem k.property)
  have e₁ : f s = s := unique X (f s) s _ m ((hl s).symm.trans first)
  have e₂ : l s = m := by
    have eq : (f s).out.val * X * (l s).val = s.out.val * X * m.val :=
      (hl s).symm.trans first
    rw [e₁] at eq
    exact Subtype.ext (mul_left_cancel eq)
  obtain ⟨k,eq⟩ := hit
  change matrixAt p m.val * matrixAt p (a.out.val * Y) =
    matrixAt p (b.out.val * Y) * matrixAt p k.val at eq
  rw [← map_mul,← map_mul] at eq
  have same := congrArg (pr p) eq
  rw [pr,pr,matrix_at,matrix_at,projGLAt_embedGLAt_same,projGLAt_embedGLAt_same] at same
  obtain ⟨v,hv⟩ := shift_column p Y m a
  change (f s,l s • a) = (s,b)
  rw [e₁,e₂]
  exact Prod.ext rfl (unique Y _ _ v k (hv.symm.trans same))

#print axioms pair_perm
end Individual
end
end Foundations.NumberTheory.AbelianSurfaces.CyclicCut
