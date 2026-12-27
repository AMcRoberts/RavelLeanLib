import Std

/- Ravel Project, various models.
Integral arithmetic shared by the face executable and OracleRealization. -/
namespace Foundations.Substitutions.Evolution.FaceTate

def balanced (height total rounded : Int) (anchor : Bool) : Int :=
  rounded + if anchor then height - total else 0

def coordinate (signedWeight entry : Int) : Int := signedWeight * entry

def digit (p k : Nat) (signedWeight entry : Int) : Int :=
  coordinate signedWeight entry % Int.ofNat (p^k)

def principal (p : Nat) (signedWeight entry pivot : Int) (diagonal : Bool) : Int :=
  digit p 2 signedWeight (entry - if diagonal then pivot else 0)

end Foundations.Substitutions.Evolution.FaceTate
