/- Ravel Project, various models
The two-sided factor complexity estimate (Morse-Hedlund argument),
proved here directly. Used for the reverse direction of coding. -/
import Foundations.Substitutions.AdelicSadic.Torsion
namespace PisotSpec.AdelicSadic
open Function
noncomputable section
variable {d : ℕ} (ω : ℤ → Fin d)

def blockAt (n : ℕ) (s : ℤ) (i : Fin n) := ω (s+i)
abbrev Factors (n : ℕ) := Set.range (blockAt ω n)

def front (n : ℕ) (x : Factors ω (n+1)) : Factors ω n :=
  ⟨fun i => x.val i.castSucc,by obtain ⟨t,ht⟩ := x.property; exact ⟨t,by rw [← ht]; rfl⟩⟩

def back (n : ℕ) (x : Factors ω (n+1)) : Factors ω n :=
  ⟨fun i => x.val i.succ,by
    obtain ⟨t,ht⟩ := x.property
    refine ⟨t+1,?_⟩
    rw [← ht]
    funext i
    simp [blockAt]; congr 1; omega⟩

theorem complexity_step (aper : ∀ p : ℕ, 0 < p → (fun k => ω (k + (p:ℤ))) ≠ ω) (n : ℕ) :
    Nat.card (Factors ω n) < Nat.card (Factors ω (n+1)) := by
  classical
  let := Fintype.ofFinite (Factors ω n)
  let := Fintype.ofFinite (Factors ω (n+1))
  let W (m) (s : ℤ) : Factors ω m := ⟨blockAt ω m s,s,rfl⟩
  have f (s) : front ω n (W (n+1) s) = W n s := rfl
  have b (s) : back ω n (W (n+1) s) = W n (s+1) := by
    apply Subtype.ext
    funext i
    change ω (s+(i.succ.val:ℤ)) = ω (s+1+(i.val:ℤ))
    congr 1
    simp; omega
  have fo : Surjective (front ω n) := by
    rintro ⟨_,s,rfl⟩; exact ⟨_,f s⟩
  have bo : Surjective (back ω n) := by
    rintro ⟨_,s,rfl⟩; exact ⟨W (n+1) (s-1),by rw [b,sub_add_cancel]⟩
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  by_contra h
  have fi : Injective (front ω n) :=
    of_not_not fun t => h (Fintype.card_lt_of_surjective_not_injective _ fo t)
  have bi : Injective (back ω n) :=
    of_not_not fun t => h (Fintype.card_lt_of_surjective_not_injective _ bo t)
  have rep : ¬ Injective (W n) := by
    intro inj
    have := Finite.of_injective _ inj
    exact not_finite ℤ
  unfold Injective at rep
  push Not at rep
  obtain ⟨s,t,eq,ne⟩ := rep
  wlog lt : s < t generalizing s t
  · exact this t s eq.symm ne.symm (by omega)
  have extn (a c) (e : W n a = W n c) : W (n+1) a = W (n+1) c := fi e
  have step (a c) : W n a = W n c ↔ W n (a+1) = W n (c+1) := by
    rw [← b,← b,bi.eq_iff]
    exact ⟨extn a c,fun h => congrArg (front ω n) h⟩
  have every (i : ℤ) : W n (s+i) = W n (t+i) := by
    induction i using Int.induction_on with
    | zero => simpa using eq
    | succ i ih => rw [← add_assoc,← add_assoc]; exact (step _ _).mp ih
    | pred i ih =>
      apply (step _ _).mpr
      rwa [add_assoc,sub_add_cancel,add_assoc t,sub_add_cancel]
  apply aper (t-s).toNat (by omega)
  funext i
  have a := congrFun (congrArg Subtype.val (extn _ _ (every (i-s)))) (0 : Fin (n+1))
  change ω (i+_) = ω i
  change ω (s+(i-s)+(0:Fin (n+1)).val) = ω (t+(i-s)+(0:Fin (n+1)).val) at a
  rw [show i+((t-s).toNat:ℤ) = t+(i-s)+(0:Fin (n+1)).val by simp; omega]
  exact a.symm.trans (by congr 1; simp)

theorem complexity (aper : ∀ p : ℕ, 0 < p → (fun k => ω (k + (p:ℤ))) ≠ ω) (n : ℕ) :
    n < Nat.card (Factors ω n) := by
  induction n with
  | zero => exact Nat.card_pos
  | succ n ih => have := complexity_step ω aper n; omega
end
end PisotSpec.AdelicSadic
