import Foundations.Substitutions.ParryPerronData
import Foundations.Substitutions.ParameterizedSubstitutionConstructor

/-!
# Constructor data of the Parry substitution

The reachability certificate and the canonical Perron root certificate of the
Parry substitution of a canonical greedy orbit. Both come from the orbit alone:
reachability from the strong connectivity of the substitution graph, the root
certificate from the Perron data whose eigenvalue is `β`.
-/

namespace Foundations.Substitutions.ParryReturn

open Foundations.WordSubstitution Foundations.Substitutions.ParryEndpoint
open Foundations.Spectral

variable {digits : List ℕ} {N : ℕ} {wrap : Option ℕ}

theorem parryMatrix_pow_eq_cast (hn : 0 < N) (k : ℕ) (i j : Fin N) :
    (parryMatrix digits N wrap hn ^ k) i j =
      (((incidenceMatrix (parrySubstitution digits N wrap hn) ^ k) i j : ℕ) : ℝ) := by
  have : parryMatrix digits N wrap hn =
      (Nat.castRingHom ℝ).mapMatrix (incidenceMatrix (parrySubstitution digits N wrap hn)) := rfl
  rw [this, ← map_pow]
  rfl

/-- **Bounded reachability of the Parry substitution**, from strong
connectivity of its graph. -/
noncomputable def parryReachability (hn : 0 < N) (O : CanonicalGreedyOrbit digits N wrap) :
    BoundedReachabilityCertificate (parrySubstitution digits N wrap hn) := by
  classical
  choose k hk using parry_hConn hn O
  refine ⟨Finset.univ.sup (fun p : Fin N × Fin N => k p.1 p.2),
    fun i j => ⟨k i j, Nat.lt_succ_of_le
      (Finset.le_sup (f := fun p : Fin N × Fin N => k p.1 p.2) (Finset.mem_univ (i, j)))⟩,
    fun i j => ?_⟩
  have h := hk i j
  rw [parryMatrix_pow_eq_cast] at h
  exact_mod_cast h

/-- The canonical Perron root certificate of the Parry substitution. -/
noncomputable def parryRootCertificate (hn : 0 < N) (O : CanonicalGreedyOrbit digits N wrap) :
    CanonicalPerronRootCertificate (parrySubstitution digits N wrap hn) :=
  CanonicalPerronRootCertificate.ofPerronData (parryPerronData hn O)

end Foundations.Substitutions.ParryReturn
