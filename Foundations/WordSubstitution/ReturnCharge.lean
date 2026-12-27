import Foundations.WordSubstitution.OccurrenceDescent
import Foundations.Substitutions.Dynamics.FiniteStrand
import Foundations.Substitutions.AdjacencyCoboundary
import Foundations.Substitutions.UniformSourceLanguage

/-!
# Return charges from finite original source-word checks

The certificate checks a finite ORIGINAL source language and its substitution
closure. Its prefix identity is then derived at EVERY iterate. Consequently
same-label returns have zero charge. No realization or spectral conclusion is
supplied as a certificate field.
-/
namespace Foundations.WordSubstitution.ReturnCharge

open Foundations.Substitutions.Dynamics
open Foundations.Substitutions.AdjacencyCoboundary
open Foundations.Substitutions.IrreducibleReturnLattice

variable {A : Type*} [Fintype A] [DecidableEq A]

structure Certificate (sigma : Substitution A) where
  language : LanguageCertificate sigma
  eta : A → ℚ
  height : A → ℚ
  onPairs : Coboundary
    (Foundations.Substitutions.Dynamics.SubstitutionRecurrence.Adjacent
      (Foundations.WordSubstitution.substituteIterate sigma language.depth language.root)) eta height

namespace Certificate
variable {sigma : Substitution A} (C : Certificate sigma)

def origin (a : A) (n : ℕ) : ℚ := C.height ((C.language.first^[n]) a)

theorem source_path (n : ℕ) (a : A) :
    ∃ b, WordPath
      (Foundations.Substitutions.Dynamics.SubstitutionRecurrence.Adjacent
        (Foundations.WordSubstitution.substituteIterate sigma C.language.depth C.language.root))
      ((C.language.first^[n]) a)
      (Foundations.WordSubstitution.substituteIterate sigma n a) b := by
  obtain ⟨b,edge⟩ := C.language.right a
  have all : ∀ k : ℕ, WordPath
      (Foundations.Substitutions.Dynamics.SubstitutionRecurrence.Adjacent
        (Foundations.WordSubstitution.substituteIterate sigma C.language.depth C.language.root))
      ((C.language.first^[k]) a)
      (Foundations.WordSubstitution.substituteIterate sigma k a) ((C.language.first^[k]) b) := by
    intro k
    induction k with
    | zero => exact WordPath.cons edge (WordPath.nil b)
    | succ k ih =>
      simpa only [Function.iterate_succ_apply',Foundations.WordSubstitution.substituteIterate_succ] using
        ih.substitute sigma C.language.first C.language.inflate
  exact ⟨_,all n⟩

/-- Complete finite source-language data imply the prefix identity at EVERY
source depth. No scalar eigencharge assumption or source adapter is used. -/
theorem prefix_at_every_depth (n : ℕ) (a : A) (pre : List A) (b : A) (suf : List A)
    (split : Foundations.WordSubstitution.substituteIterate sigma n a = pre++[b]++suf) :
    (pre.map C.eta).sum = C.height b-C.origin a n := by
  obtain ⟨last,path⟩ := C.source_path n a
  rw [split] at path
  exact telescope C.onPairs (path.cutPrefix pre suf)

theorem same_label_return_zero (n : ℕ) (a : A)
    (pre suf pre' suf' : List A) (b : A)
    (left : Foundations.WordSubstitution.substituteIterate sigma n a = pre++[b]++suf)
    (right : Foundations.WordSubstitution.substituteIterate sigma n a = pre'++[b]++suf') :
    (pre.map C.eta).sum-(pre'.map C.eta).sum = 0 := by
  rw [C.prefix_at_every_depth n a pre b suf left,
    C.prefix_at_every_depth n a pre' b suf' right,sub_self]

def evaluate : StrandLattice A →+ ℚ where
  toFun v := ∑ a, C.eta a*(v a : ℚ)
  map_zero' := by simp
  map_add' v w := by simp [Int.cast_add,mul_add,Finset.sum_add_distrib]

theorem evaluate_word (w : List A) : C.evaluate (wordVector w) = (w.map C.eta).sum := by
  induction w with
  | nil => simp [evaluate,wordVector]
  | cons a w ih =>
    have vector : wordVector (a::w) = basisVector a+wordVector w := by
      simpa only [List.singleton_append,wordVector_singleton] using wordVector_append [a] w
    rw [vector,map_add,ih]
    simp [evaluate,basisVector]

theorem evaluate_basis (a : A) : C.evaluate (basisVector a) = C.eta a := by
  simpa only [wordVector_singleton,List.map_singleton,List.sum_singleton] using C.evaluate_word [a]

/-- One actual source iterate with FOUR literal cuts, including the
same-label return. This is the source-realization constraint that a virtual
integer overlap graph alone does not provide. -/
theorem four_occurrence_charge_zero (n : ℕ) (root plus minus rLeft rRight : A)
    (pp ps mp ms lp ls rp rs : List A)
    (hp : Foundations.WordSubstitution.substituteIterate sigma n root = pp++[plus]++ps)
    (hm : Foundations.WordSubstitution.substituteIterate sigma n root = mp++[minus]++ms)
    (hl : Foundations.WordSubstitution.substituteIterate sigma n root = lp++[rLeft]++ls)
    (hr : Foundations.WordSubstitution.substituteIterate sigma n root = rp++[rRight]++rs)
    (sameReturn : rLeft=rRight) :
    C.evaluate (wordVector mp-wordVector pp-(wordVector lp-wordVector rp))-
      C.height minus+C.height plus = 0 := by
  rw [map_sub,map_sub,map_sub,C.evaluate_word,C.evaluate_word,C.evaluate_word,C.evaluate_word,
    C.prefix_at_every_depth n root mp minus ms hm,
    C.prefix_at_every_depth n root pp plus ps hp,
    C.prefix_at_every_depth n root lp rLeft ls hl,
    C.prefix_at_every_depth n root rp rRight rs hr,sameReturn]
  ring

/-- A charge with no original linear component is constant on all source
labels. The finite language certificate covers every original letter. -/
theorem height_constant_of_eta_zero (zero : C.eta = 0) :
    ∀ a b, C.height a = C.height b := by
  have each (a : A) : C.height a = C.origin C.language.root C.language.depth := by
    obtain ⟨b,i,hi,ha,hb⟩ := C.language.right a
    have member : a ∈ Foundations.WordSubstitution.substituteIterate sigma C.language.depth C.language.root := by
      rw [← ha]
      exact List.getElem_mem (by omega)
    obtain ⟨pre,suf,split⟩ := List.mem_iff_append.mp member
    have h := C.prefix_at_every_depth C.language.depth C.language.root pre a suf
      (by simpa only [List.append_assoc,List.singleton_append] using split)
    rw [zero] at h
    change (pre.map (fun _ : A => (0 : ℚ))).sum = _ at h
    have hz : 0 = C.height a-C.origin C.language.root C.language.depth := by simpa using h
    exact sub_eq_zero.mp hz.symm
  exact fun a b => (each a).trans (each b).symm

/-- The same cochain is a coboundary on the ENTIRE legal source language.
Arbitrary adjacency walks are not asserted to be legal source words. -/
theorem source_coboundary : Coboundary
    (Foundations.Substitutions.UniformSourceLanguage.LegalPair sigma) C.eta C.height := by
  intro a b legal
  obtain ⟨n,root,adjacent⟩ := legal
  obtain ⟨pre,suf,split⟩ := Foundations.Substitutions.ReturnLatticeLanguage.factor_of_adjacent adjacent
  have first := C.prefix_at_every_depth n root pre a (b::suf)
    (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using split)
  have second := C.prefix_at_every_depth n root (pre++[a]) b suf
    (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using split)
  simp only [List.map_append,List.sum_append,List.map_singleton,List.sum_singleton] at second
  linarith

/-- The ORIGINAL dual action has an eventually periodic orbit on the
certified cochain, including transient/zero and rotating directions. -/
theorem dual_eventually_periodic : ∃ r s : ℕ, r < s ∧
    (action sigma)^[r] C.eta = (action sigma)^[s] C.eta := by
  obtain ⟨r,s,less,repeats⟩ := coboundaries_eventually_periodic sigma
    C.language.first C.language.inflate C.language.right
  exact ⟨r,s,less,repeats C.eta C.height C.onPairs⟩

/-- **Every certified source.** A nontrivial certified charge PRODUCES a nonzero original
dual carrier, namely the certified cochain itself, together with its period under the
original dual action. No spectral hypothesis. -/
theorem nontrivial_source_charge_periodic_carrier
    (plus minus : A) (D : StrandLattice A)
    (nonzero : C.evaluate D-C.height minus+C.height plus ≠ 0) :
    C.eta ≠ 0 ∧ ∃ r s : ℕ, r < s ∧ (action sigma)^[r] C.eta = (action sigma)^[s] C.eta := by
  refine ⟨fun zero => ?_, C.dual_eventually_periodic⟩
  have heights := C.height_constant_of_eta_zero zero plus minus
  apply nonzero
  simp [evaluate,zero,heights]

/-- The produced carrier forces an ORIGINAL eigenvalue `0` or root of unity. No
charge-existence, eigenvalue, or finite-order assertion is hidden among the premises. -/
theorem nontrivial_source_charge_forces_periodic_eigenvalue
    (plus minus : A) (D : StrandLattice A)
    (nonzero : C.evaluate D-C.height minus+C.height plus ≠ 0) :
    ¬ OriginalAperiodic sigma := by
  intro aper
  obtain ⟨ne,r,s,less,repeats⟩ := C.nontrivial_source_charge_periodic_carrier plus minus D nonzero
  apply ne
  apply aper.action C.eta r s less
  simp only [Module.End.pow_apply]
  change (action sigma)^[r] C.eta = (action sigma)^[s] C.eta
  exact repeats

/-- In particular original reducibility: the Perron root is a real root `> 1`. -/
theorem nontrivial_source_charge_forces_original_reducibility
    (P : Foundations.Spectral.PerronData sigma) (root : A)
    (plus minus : A) (D : StrandLattice A)
    (nonzero : C.evaluate D-C.height minus+C.height plus ≠ 0) :
    ¬ Irreducible (originalMatrix sigma).charpoly := fun irreducible =>
  C.nontrivial_source_charge_forces_periodic_eigenvalue plus minus D nonzero
    (originalAperiodic_of_irreducible sigma irreducible P.lam P.lam_gt_one
      (Foundations.Substitutions.UniformSourceLanguage.original_perron_root sigma P root))

end Certificate
end Foundations.WordSubstitution.ReturnCharge
