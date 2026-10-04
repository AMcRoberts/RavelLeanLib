import Foundations.Substitutions.ParryComputedData
import Foundations.Substitutions.GreedyCertificateGenerator
import Foundations.Spectral.GeneralHNF

/-!
# Exact algebraic data of the weight module

Everything here is exact linear algebra over `ℚ`, computed from the relation alone.

* the weight module `M = ℤ{ω_b}` of the Parry letters, as an HNF basis in the power basis
  of the ring, and its index in the ring (`1` means the weights span the whole ring);
* the trace form `Tr(β^(i+j)) = tr(A^(i+j))` of the ring, `A` the companion matrix;
* the trace dual of `M`: the basis `ξ_k` with `Tr(ξ_k · b_l) = δ_kl`, in power-basis
  coordinates, and the Perron value of each `ξ_k`.

This is data, not a spectral theorem.  The statement that this module is the eigenvalue
group of the pure-point system is the cited Minervino--Thuswaldner/Baake--Lenz step that the
tiling and conjugacy chain feeds; nothing here asserts it.
-/

namespace Implementation
namespace Substitutions

open Foundations.Spectral Foundations.FiniteAdelicCarrier.Executable
open Foundations.Substitutions Foundations.Substitutions.CertificateGenerator

/-- The weight module's HNF basis, in the power basis of the relation's ring. -/
def weightModuleBasis (p : ParrySourceParam) : List ZVector :=
  hnfBasis p.1.length ((List.finRange p.scan.N).map p.weight)

/-- Index of the weight module in the ring: the product of the HNF diagonal. -/
def weightModuleIndex (p : ParrySourceParam) : ℕ :=
  ((List.range p.1.length).map fun j =>
    (zcoeff ((weightModuleBasis p).getD j []) j).natAbs).prod

/-- The trace form of the ring on the power basis: `Tr(β^(i+j)) = tr(A^(i+j))`. -/
def ringTraceGram (rel : List ℤ) : Mat :=
  (Array.range rel.length).map fun i => (Array.range rel.length).map fun j =>
    (((betaCompanionMatrix ⟨rel.length, rel.map Neg.neg⟩) ^ (i + j)).trace : ℤ)

/-- Rational inverse of a square matrix by Gauss--Jordan on each unit column. -/
def invertMat (n : ℕ) (M : Mat) : Option Mat := do
  let cols ← (List.range n).mapM fun c =>
    solveAug n ((Array.range n).map fun r =>
      (Array.range (n + 1)).map fun k =>
        if k = n then (if r = c then 1 else 0) else M.get r k)
  pure ((Array.range n).map fun r => (Array.range n).map fun c => (cols[c]!)[r]!)

/-- The trace dual of the weight module: rows `C_k` with `ξ_k = Σ_m C_km β^m` and
`Tr(ξ_k b_l) = δ_kl`, where `b_l` is the HNF basis of the weight module. -/
def weightTraceDual (p : ParrySourceParam) : Option Mat := do
  let n := p.1.length
  let B : Mat := (Array.range n).map fun l => (Array.range n).map fun i =>
    (zcoeff ((weightModuleBasis p).getD l []) i : ℚ)
  let G := ringTraceGram p.1
  -- N = G Bᵀ, rows m, columns l
  let N : Mat := (Array.range n).map fun m => (Array.range n).map fun l =>
    (List.range n).foldl (fun acc i => acc + G.get m i * B.get l i) 0
  invertMat n N

/-- The Perron value (real embedding at the principal root) of a power-basis vector,
using a bisection-bracketed rational approximation of `β`. -/
def perronValue (rel : List ℤ) (row : Array ℚ) : Float :=
  match bracketUpper rel with
  | none => 0
  | some hi =>
    let (lo, hi) := bisectBracket rel (3 / 2) hi 60
    let β : ℚ := (lo + hi) / 2
    let q : ℚ := (List.range rel.length).foldl (fun acc m => acc + row[m]! * β ^ m) 0
    Float.ofInt q.num / Float.ofNat q.den

end Substitutions
end Implementation
