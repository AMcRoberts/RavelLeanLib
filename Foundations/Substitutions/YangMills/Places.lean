import Foundations.Substitutions.YangMills.Cayley

/-! Several places at once, each moving on its own.

Two systems of momenta combine into one whose move acts in each part separately, so a part that cannot
move does not stop the other. -/

namespace Foundations.Substitutions.YangMills

variable {G H A B : Type*} [Group G] [Group H] [AddCommGroup A] [AddCommGroup B] [DistribMulAction G A] [DistribMulAction H B]

/-- Two parts acting on two parts. -/
@[reducible] def partsAction : DistribMulAction (G × H) (A × B) where
  smul g a := (g.1 • a.1,g.2 • a.2)
  one_smul a := Prod.ext (one_smul G a.1) (one_smul H a.2)
  mul_smul g h a := Prod.ext (mul_smul g.1 h.1 a.1) (mul_smul g.2 h.2 a.2)
  smul_zero g := Prod.ext (smul_zero g.1) (smul_zero g.2)
  smul_add g a b := Prod.ext (smul_add g.1 a.1 b.1) (smul_add g.2 a.2 b.2)

/-- Momenta of two places, each with its own move. -/
def Momenta.both (P : Momenta G A) (Q : Momenta H B) : letI := partsAction (G := G) (H := H) (A := A) (B := B)
    Momenta (G × H) (A × B) :=
  letI := partsAction (G := G) (H := H) (A := A) (B := B)
  { move := fun a => (P.move a.1,Q.move a.2)
    move_smul := fun g a => Prod.ext (P.move_smul g.1 a.1) (Q.move_smul g.2 a.2)
    move_neg := fun a => Prod.ext (P.move_neg a.1) (Q.move_neg a.2)
    move_fix := fun a => Prod.ext (P.move_fix a.1) (Q.move_fix a.2) }

/-- Each place sees only its own move. -/
theorem both_parts (P : Momenta G A) (Q : Momenta H B) (a : A × B) :
    letI := partsAction (G := G) (H := H) (A := A) (B := B)
    ((Momenta.both P Q).move a).1 = P.move a.1 ∧ ((Momenta.both P Q).move a).2 = Q.move a.2 := ⟨rfl,rfl⟩

end Foundations.Substitutions.YangMills
