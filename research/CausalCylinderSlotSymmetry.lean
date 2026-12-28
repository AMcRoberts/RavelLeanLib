import research.CausalCylinderIndexedCells
namespace NativePisotInterface.Singular.Past.Wilson.Orbit.Cells
open MeasureTheory Filter Topology YangMills Foundations.Substitutions.WilsonTick
open CloverNative Bands Bands.Wordwise CloverNative.Assembly
open Waiting.ReturnPair.HistorySlots (slotSmear smear_exact slotMoment)
open scoped Classical
noncomputable section
variable {g : GaugeGroup} {s : ℝ} {N p d : ℕ} {J : Type} [Fintype J]

def shape : Token → Token
  | .inl (.inl (.plaquette w)) => .inl (.inl (.plaquette w))
  | _ => .inl (.inr 1)

def amplitude (g : GaugeGroup) (s : ℝ) (N p : ℕ) : Token → ℂ
  | .inl (.inl (.plaquette _)) => 1
  | .inl (.inl (.zeroInDegree _)) => 0
  | .inl (.inl (.trace c)) | .inl (.inr c) => c
  | .inr c => (factor g s N p : ℂ) * c

theorem split_component (v : Token) (x : Site (ravelLattice g s N p))
    (U : Configuration g (ravelLattice g s N p)) (a : Index g) :
    component g s N p v x U a =
      amplitude g s N p v * component g s N p (shape v) x U a := by
  rcases v with ((w|c)|c)
  · cases w <;> cases a <;> simp [component,facePart,scalarPart,shape,amplitude,center]; ring
  · cases a <;> simp [component,facePart,scalarPart,shape,amplitude,center]; ring
  · cases a <;> simp [component,facePart,scalarPart,shape,amplitude,center]; ring

variable (e : J ≃ Fin d) (v : Fin d → Token)

theorem exchange (π : Equiv.Perm J) (h : ∀ j, shape (v (e (π j))) = shape (v (e j)))
    (z : J → Site (ravelLattice g s N p)) (a : J → Index g)
    (U : Configuration g (ravelLattice g s N p)) :
    integrand e g s N p v (z ∘ π) (a ∘ π) U = integrand e g s N p v z a U := by
  unfold integrand
  conv_lhs => arg 2; ext j; rw [split_component]
  conv_rhs => arg 2; ext j; rw [split_component]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  apply congrArg (_ * ·)
  refine Fintype.prod_equiv π _ _ fun j => ?_
  rw [h j]
  rfl

theorem exchange_moment (π : Equiv.Perm J) (h : ∀ j, shape (v (e (π j))) = shape (v (e j)))
    (z : J → Site (ravelLattice g s N p)) :
    slotMoment (lattice g s) N p e v (z ∘ π) = slotMoment (lattice g s) N p e v z := by
  refine (indexed_moment e g s N p v (z ∘ π)).trans (Eq.trans ?_ (indexed_moment e g s N p v z).symm)
  symm
  refine Fintype.sum_equiv (Equiv.arrowCongr π.symm (Equiv.refl (Index g))) _ _ fun a => ?_
  exact integral_congr_ae (Eventually.of_forall fun U => (exchange e v π h z a U).symm)
#print axioms exchange_moment

abbrev Orders := {π : Equiv.Perm J // ∀ j, shape (v (e (π j))) = shape (v (e j))}

def reading (g : GaugeGroup) (s : ℝ) (N p : ℕ)
    (t : WilsonFamily.SeparatedTest d) (z : J → Site (ravelLattice g s N p)) : ℂ :=
  t (WithLp.toLp 2 fun i => (lattice g s).place N p (z (e.symm i)))

def average (g : GaugeGroup) (s : ℝ) (N p : ℕ)
    (t : WilsonFamily.SeparatedTest d) (z : J → Site (ravelLattice g s N p)) : ℂ :=
  (∑ π : Orders e v, reading e g s N p t (z ∘ π.val)) / Fintype.card (Orders e v)

theorem unrestricted (g : GaugeGroup) (s : ℝ) (N p : ℕ) (t : WilsonFamily.SeparatedTest d) :
    ((lattice g s).mesh N : ℂ)^(4*d) *
      ∑ z : J → Site (ravelLattice g s N p), average e v g s N p t z *
        slotMoment (lattice g s) N p e v z = (lattice g s).smear N p v t := by
  refine Eq.trans ?_ (smear_exact (lattice g s) N p e v t)
  let f := fun z : J → Site (ravelLattice g s N p) =>
    reading e g s N p t z * slotMoment (lattice g s) N p e v z
  apply congrArg (((lattice g s).mesh N : ℂ)^(4*d) * ·)
  have step (z : J → Site (ravelLattice g s N p)) :
      average e v g s N p t z * slotMoment (lattice g s) N p e v z =
        (∑ π : Orders e v, f (z ∘ π.val)) / Fintype.card (Orders e v) := by
    unfold average
    rw [div_mul_eq_mul_div,Finset.sum_mul]
    refine congrArg (· / (Fintype.card (Orders e v) : ℂ)) (Finset.sum_congr rfl fun π _ => ?_)
    exact congrArg (_ * ·) (exchange_moment e v π.val π.property z).symm
  have reindex (π : Orders e v) : ∑ z, f (z ∘ π.val) = ∑ z, f z :=
    Fintype.sum_equiv (Equiv.arrowCongr π.val.symm (Equiv.refl (Site (ravelLattice g s N p))))
      _ _ (fun _ => rfl)
  let : Nonempty (Orders e v) := ⟨⟨Equiv.refl J,fun _ => rfl⟩⟩
  have nz : (Fintype.card (Orders e v) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  change _ = ∑ z, f z
  simp_rw [step]
  rw [← Finset.sum_div,Finset.sum_comm]
  simp_rw [reindex]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm,mul_div_cancel_right₀ _ nz]

#print axioms unrestricted

def fluctuation (g : GaugeGroup) (s : ℝ) (N p : ℕ) (t : WilsonFamily.SeparatedTest d) :=
  ((lattice g s).mesh N : ℂ)^(4*d) *
    ∑ z : J → Site (ravelLattice g s N p),
      (reading e g s N p t z - average e v g s N p t z) * slotMoment (lattice g s) N p e v z

theorem fluctuation_zero (g : GaugeGroup) (s : ℝ) (N p : ℕ) (t : WilsonFamily.SeparatedTest d) :
    fluctuation e v g s N p t = 0 := by
  unfold fluctuation
  simp_rw [sub_mul]
  rw [Finset.sum_sub_distrib,mul_sub,unrestricted]
  exact sub_eq_zero.mpr (smear_exact (lattice g s) N p e v t)
#print axioms fluctuation_zero
end
end NativePisotInterface.Singular.Past.Wilson.Orbit.Cells
