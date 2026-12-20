import Implementation.Substitutions.SourceContactCofinality
import Implementation.Substitutions.SourceReturnTransport
import Foundations.Substitutions.ComponentActions.OriginalCoordinateObservability
import Foundations.WordSubstitution.FiniteSubstitution

/-! ORIGINAL irreducibility plus the EXISTING checked word derive uniform
eventual alphabet completeness. No extra source primitivity adapter is an
input. This connects legal finite seeds to the contact decoder's language.
-/
namespace Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge

open Foundations Foundations.Substitutions
open Foundations.Substitutions.Dynamics
open Foundations.Substitutions.Dynamics.SubstitutionRecurrence
open Foundations.Substitutions.ComponentActions
open Foundations.Substitutions.ReturnLatticeLanguage
open SourcePairReturn

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem source_rational_power_count (p : SourceData) (k : ℕ) (a b : Fin p.N) :
    ((((incidenceMatrixInt p.sigma).map (Int.castRingHom ℚ))^k) a b)=
      ((Foundations.WordSubstitution.substituteIterate p.sigma k b).count a : ℚ) := by
  let M := Foundations.incidenceMatrix p.sigma
  have count : (M^k) a b=(Foundations.WordSubstitution.substituteIterate p.sigma k b).count a := by
    have h := congrFun (Foundations.incidenceMatrix_pow_mulVec_letter p.sigma k b) a
    have singleton : Foundations.parikh [b]=(Pi.single b 1 : Fin p.N → ℕ) := by
      funext x
      simp [Foundations.parikh,List.count_cons,List.count_nil,Pi.single_apply,eq_comm]
    rw [singleton,Matrix.mulVec_single_one] at h
    exact h
  have map : (incidenceMatrixInt p.sigma).map (Int.castRingHom ℚ)=M.map (Nat.castRingHom ℚ) := by
    ext x y
    simp [incidenceMatrixInt,M,Foundations.incidenceMatrix,Foundations.WordSubstitution.incidenceMatrix]
  rw [map,← Matrix.map_pow]
  change ((M^k) a b : ℚ)=_
  rw [count]

theorem source_original_reaches (p : SourceData)
    (irreducible : Irreducible ((incidenceMatrixInt p.sigma).charpoly.map (Int.castRingHom ℚ)))
    (a b : Fin p.N) : ∃ k, a∈Foundations.WordSubstitution.substituteIterate p.sigma k b := by
  have ir : Irreducible ((incidenceMatrixInt p.sigma).map (Int.castRingHom ℚ)).charpoly := by
    simpa only [Matrix.charpoly_map] using irreducible
  obtain ⟨k,nonzero⟩ := exists_nonzero_power_entry _ ir a b
  rw [source_rational_power_count] at nonzero
  have count : 0<(Foundations.WordSubstitution.substituteIterate p.sigma k b).count a := by
    by_contra zero
    have equal : (Foundations.WordSubstitution.substituteIterate p.sigma k b).count a=0 := by omega
    exact nonzero (by rw [equal]; norm_num)
  exact ⟨k,List.count_pos_iff.mp count⟩

theorem source_checked_word_contains (p : SourceData) (a : Fin p.N) : a∈returnTestWord p := by
  obtain ⟨b,i,hi,ha,hb⟩ := (returnTestWord_certificate p).1 a
  exact ha ▸ List.getElem_mem (by omega : i<(returnTestWord p).length)

theorem source_returnDepth_positive (p : SourceData) : 0<p.returnDepth := by
  obtain ⟨b,i,hi,ha,hb⟩ := (returnTestWord_certificate p).1 ⟨0,p.N_pos⟩
  by_contra missing
  have zero : p.returnDepth=0 := by omega
  simp only [returnTestWord,zero,Foundations.WordSubstitution.substituteIterate_zero,
    List.length_singleton] at hi
  omega

theorem source_every_letter_has_parent (p : SourceData) (b : Fin p.N) : ∃ a, b∈p.sigma a := by
  have present := source_checked_word_contains p b
  change b∈Foundations.WordSubstitution.substituteIterate p.sigma p.returnDepth ⟨0,p.N_pos⟩ at present
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (source_returnDepth_positive p))
  rw [hk,Foundations.WordSubstitution.substituteIterate_succ] at present
  obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp present
  exact ⟨a,ha⟩

theorem source_complete_word_substitute (p : SourceData) (w : List (Fin p.N))
    (complete : ∀ a, a∈w) : ∀ b, b∈Foundations.WordSubstitution.substituteWord p.sigma w := by
  intro b
  obtain ⟨a,ha⟩ := source_every_letter_has_parent p b
  exact List.mem_flatMap.mpr ⟨a,complete a,ha⟩

theorem source_complete_iterate_later (p : SourceData) (a : Fin p.N) (k : ℕ)
    (complete : ∀ b, b∈Foundations.WordSubstitution.substituteIterate p.sigma k a)
    (n : ℕ) (later : k≤n) : ∀ b, b∈Foundations.WordSubstitution.substituteIterate p.sigma n a := by
  induction n,later using Nat.le_induction with
  | base => exact complete
  | succ n hn ih => exact source_complete_word_substitute p _ ih

/-- All sufficiently large original supertiles contain every original
letter, with one common bound derived from ORIGINAL irreducibility. -/
theorem source_eventually_complete (p : SourceData)
    (irreducible : Irreducible ((incidenceMatrixInt p.sigma).charpoly.map (Int.castRingHom ℚ))) :
    ∃ K : ℕ, ∀ n≥K, ∀ a b : Fin p.N,
      b∈Foundations.WordSubstitution.substituteIterate p.sigma n a := by
  classical
  choose depth reaches using fun a => source_original_reaches p irreducible ⟨0,p.N_pos⟩ a
  have initial (a b : Fin p.N) : b∈Foundations.WordSubstitution.substituteIterate p.sigma (depth a+p.returnDepth) a := by
    rw [iterate_add]
    exact List.mem_flatMap.mpr ⟨⟨0,p.N_pos⟩,reaches a,source_checked_word_contains p b⟩
  let K := ∑ a : Fin p.N, depth a+p.returnDepth
  have bound (a : Fin p.N) : depth a+p.returnDepth≤K :=
    Finset.single_le_sum (f := fun a => depth a+p.returnDepth)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
  exact ⟨K,fun n hn a => source_complete_iterate_later p a _ (initial a) n ((bound a).trans hn)⟩

theorem source_legal_word_eventually_infix (p : SourceData)
    (irreducible : Irreducible ((incidenceMatrixInt p.sigma).charpoly.map (Int.castRingHom ℚ)))
    (w : List (Fin p.N)) (legal : PhysicalWordRealization.LegalWord p.sigma w) :
    ∃ N : ℕ, ∀ n≥N, ∀ a : Fin p.N,
      w.IsInfix (Foundations.WordSubstitution.substituteIterate p.sigma n a) := by
  obtain ⟨depth,b,subword⟩ := legal
  obtain ⟨K,complete⟩ := source_eventually_complete p irreducible
  refine ⟨K+depth,?_⟩
  intro n hn a
  have present := complete (n-depth) (by omega) a b
  have embedded := List.infix_flatMap_of_mem present
    (fun b => Foundations.WordSubstitution.substituteIterate p.sigma depth b)
  have equal := iterate_add p.sigma (n-depth) depth a
  rw [Nat.sub_add_cancel (by omega : depth≤n)] at equal
  apply subword.trans
  simpa only [equal] using embedded

end Foundations.Substitutions.Geometry.AdelicRepresentation.MinervinoThuswaldnerBridge
