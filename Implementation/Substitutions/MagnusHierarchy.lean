import Foundations.Substitutions.Dynamics.MagnusExactSpectrum
import Foundations.Substitutions.Dynamics.SubstitutionMagnusCut

/-!
Run: lake env lean --run Implementation/Substitutions/MagnusHierarchy.lean
     2 '[[0,1],[1,0]]'

The input is an arbitrary finite substitution, indexed from zero. Output
includes the complete basis, exact ordered coefficient matrix, and ascending
rational characteristic-polynomial coefficients. The arithmetic algorithm
is proved correct in MagnusExactSpectrum; no verdict search is performed.
-/

namespace Implementation.Substitutions.MagnusHierarchy

open Foundations.WordSubstitution
open Foundations.Substitutions.Dynamics.SubstitutionMagnus

def fromImages (images : Array (Array ℕ)) : Substitution (Fin images.size) :=
  fun a => images[a.val].toList.filterMap fun b =>
    if h : b < images.size then some ⟨b, h⟩ else none

def levelIndices (n : ℕ) : (d : ℕ) → List (Fin d → Fin n)
  | 0 => [Fin.elim0]
  | d + 1 => (List.finRange n).flatMap fun a =>
      (levelIndices n d).map (fun v => Fin.cons a v)

def indices (n : ℕ) : (d : ℕ) → List (DegreeIndex (Fin n) d)
  | 0 => levelIndices n 0
  | d + 1 => (indices n d).map Sum.inl ++ (levelIndices n (d + 1)).map Sum.inr

theorem mem_levelIndices (n d : ℕ) (v : Fin d → Fin n) : v ∈ levelIndices n d := by
  induction d with
  | zero =>
    simp only [levelIndices, List.mem_singleton]
    funext i
    exact Fin.elim0 i
  | succ d ih =>
    apply List.mem_flatMap.mpr
    refine ⟨v 0, by simp, List.mem_map.mpr ⟨Fin.tail v, ih (Fin.tail v), ?_⟩⟩
    exact Fin.cons_self_tail v

theorem levelIndices_length (n d : ℕ) : (levelIndices n d).length = n ^ d := by
  induction d with
  | zero => simp [levelIndices]
  | succ d ih => simp [levelIndices, List.length_flatMap, ih, pow_succ, mul_comm]

theorem levelIndices_nodup (n d : ℕ) : (levelIndices n d).Nodup := by
  have hu : (levelIndices n d).toFinset = Finset.univ := by
    ext v
    simp [mem_levelIndices]
  have hc : (levelIndices n d).toFinset.card = (levelIndices n d).length := by
    rw [hu, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      levelIndices_length]
  have hm : (↑(levelIndices n d) : Multiset (Fin d → Fin n)).Nodup :=
    (Multiset.toFinset_card_eq_card_iff_nodup).mp hc
  exact Multiset.coe_nodup.mp hm

theorem mem_indices (n d : ℕ) (v : DegreeIndex (Fin n) d) : v ∈ indices n d := by
  induction d with
  | zero => exact mem_levelIndices n 0 v
  | succ d ih =>
    cases v with
    | inl v => exact List.mem_append_left _ (List.mem_map.mpr ⟨v, ih v, rfl⟩)
    | inr v => exact List.mem_append_right _ (List.mem_map.mpr ⟨v, mem_levelIndices n _ v, rfl⟩)

theorem indices_nodup (n d : ℕ) : (indices n d).Nodup := by
  induction d with
  | zero => exact levelIndices_nodup n 0
  | succ d ih =>
    apply List.nodup_append'.mpr
    refine ⟨ih.map Sum.inl_injective, (levelIndices_nodup n (d + 1)).map Sum.inr_injective, ?_⟩
    simp [List.disjoint_left]

def enumEquiv (n d : ℕ) : Fin (indices n d).length ≃ DegreeIndex (Fin n) d where
  toFun i := (indices n d)[i.val]
  invFun v := ⟨(indices n d).idxOf v, List.idxOf_lt_length_of_mem (mem_indices n d v)⟩
  left_inv i := by
    apply Fin.ext
    exact (indices_nodup n d).idxOf_getElem i.val i.isLt
  right_inv v := List.getElem_idxOf (List.idxOf_lt_length_of_mem (mem_indices n d v))

theorem enumerated_charpoly (images : Array (Array ℕ)) (d : ℕ) :
    (Matrix.of fun i j : Fin (indices images.size d).length =>
      finiteAction (fromImages images) d (enumEquiv images.size d i)
        (enumEquiv images.size d j)).charpoly =
      (finiteAction (fromImages images) d).charpoly :=
  Matrix.charpoly_reindex (enumEquiv images.size d).symm _

def run (images : Array (Array ℕ)) (degree : ℕ) : IO Unit := do
  let σ := fromImages images
  let basis := (indices images.size degree).toArray
  let rows := matrixData (fun i j : Fin basis.size =>
    (finiteAction σ degree basis[i.val] basis[j.val] : ℤ))
  let M : Matrix (Fin basis.size) (Fin basis.size) ℚ := dataMatrix rows
  IO.println s!"images={images}"
  IO.println s!"degree={degree}; dimension={basis.size}"
  IO.println s!"basis={basis.map (fun x => (basisWord degree x).map Fin.val)}"
  (← IO.getStdout).flush
  IO.println "ordered coefficient matrix (output words by input words):"
  (← IO.getStdout).flush
  for i in List.finRange basis.size do
    IO.println s!"{(List.finRange basis.size).map (fun j => M i j)}"
    (← IO.getStdout).flush
  IO.println s!"characteristic polynomial, ascending coefficients={exactCoefficients M}"
  (← IO.getStdout).flush
  IO.println "diagonal factors, ascending coefficients:"
  for d in List.range (degree + 1) do
    let dbasis := (levelIndices images.size d).toArray
    let D : Matrix (Fin dbasis.size) (Fin dbasis.size) ℚ :=
      fun i j => (tensorBlock σ d dbasis[i.val] dbasis[j.val] : ℤ)
    IO.println s!"degree {d}: {exactCoefficients D}"

end Implementation.Substitutions.MagnusHierarchy

def main (args : List String) : IO UInt32 := do
  match args with
  | [depth, source] =>
    match depth.toNat?, Lean.Json.parse source with
    | some d, .ok json =>
      match Lean.fromJson? (α := Array (Array ℕ)) json with
      | .ok images =>
        if images.all (fun w => w.all (fun a => a < images.size)) then
          Implementation.Substitutions.MagnusHierarchy.run images d
          return 0
        else
          IO.eprintln "Each image letter must be smaller than the number of images."
          return 1
      | .error message => IO.eprintln message; return 1
    | _, _ => IO.eprintln "Expected a natural degree and a JSON array of image arrays."; return 1
  | _ =>
    IO.eprintln "Usage: MagnusHierarchy DEGREE '[[0,1],[1,0]]'"
    return 1
