/- Ravel Project, various models
Compatible torsion and its integral scalar action. All coordinates
are evaluations on the original group, even at bad primes. -/
import Mathlib
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Tate
noncomputable section

variable (p : ℕ) [Fact p.Prime] (M : Type*) [AddCommGroup M]

def threads : AddSubgroup (ℕ → M) where
  carrier := {x | x 0 = 0 ∧ ∀ n, p • x (n+1) = x n}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨a,b⟩ ⟨c,d⟩
    simp only [Set.mem_ofPred_eq,Pi.add_apply,a,c,zero_add,smul_add,b,d,and_self,forall_const]
  neg_mem' := by
    rintro x ⟨a,b⟩
    simp [a,b]

abbrev ModuleAt := ↥(threads p M)
variable {M p}

omit [Fact p.Prime] in
theorem drop (x : ModuleAt p M) (n m : ℕ) :
    p^n • x.val (m+n) = x.val m := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,mul_smul,← Nat.add_assoc,x.property.2,ih]

omit [Fact p.Prime] in
theorem torsion (x : ModuleAt p M) (n : ℕ) : p^n • x.val n = 0 := by
  simpa only [zero_add,x.property.1] using drop x n 0

omit [Fact p.Prime] in
theorem same_scalar (x : ModuleAt p M) (n : ℕ) {a b : ℕ}
    (h : (a : ZMod (p^n)) = b) : a • x.val n = b • x.val n := by
  have reduce (m : ℕ) : (m % p^n) • x.val n = m • x.val n := by
    have e := congrArg (fun j : ℕ => j • x.val n) (Nat.mod_add_div m (p^n))
    simp only [add_smul,mul_comm (p^n),mul_smul,torsion,smul_zero,add_zero] at e
    exact e
  rw [← reduce a,← reduce b,(ZMod.natCast_eq_natCast_iff' _ _ _).mp h]

def digit (a : ℤ_[p]) (n : ℕ) := (PadicInt.toZModPow n a).val

theorem digit_cast (a : ℤ_[p]) (m n : ℕ) (le : m ≤ n) :
    (digit a n : ZMod (p^m)) = PadicInt.toZModPow m a := by
  rw [digit,← ZMod.cast_eq_val,PadicInt.cast_toZModPow m n le]

instance scalar : SMul ℤ_[p] (ModuleAt p M) where
  smul a x := ⟨fun n => digit a n • x.val n,by
    constructor
    · simp only [x.property.1,smul_zero]
    · intro n
      rw [smul_comm,x.property.2]
      exact same_scalar x n ((digit_cast a n (n+1) (Nat.le_succ n)).trans
        (digit_cast a n n le_rfl).symm)⟩

theorem eval_smul (a : ℤ_[p]) (x : ModuleAt p M) (n : ℕ) :
    (a • x : ModuleAt p M).val n = digit a n • x.val n := rfl

instance moduleAt : Module ℤ_[p] (ModuleAt p M) where
  one_smul x := by
    apply Subtype.ext; funext n
    rw [eval_smul]
    exact (same_scalar x n (a := digit (1:ℤ_[p]) n) (b := 1)
      (by rw [digit_cast _ _ _ le_rfl,map_one,Nat.cast_one])).trans (one_smul ℕ _)
  mul_smul a b x := by
    apply Subtype.ext; funext n
    rw [eval_smul,eval_smul,eval_smul,← mul_smul]
    exact same_scalar x n (by simp only [Nat.cast_mul,digit_cast _ _ _ le_rfl,map_mul])
  smul_zero a := by
    apply Subtype.ext; funext n
    exact smul_zero (digit a n)
  smul_add a x y := by
    apply Subtype.ext; funext n
    exact smul_add (digit a n) (x.val n) (y.val n)
  add_smul a b x := by
    apply Subtype.ext; funext n
    change digit (a+b) n • x.val n = digit a n • x.val n + digit b n • x.val n
    rw [← add_smul]
    exact same_scalar x n (by simp only [Nat.cast_add,digit_cast _ _ _ le_rfl,map_add])
  zero_smul x := by
    apply Subtype.ext; funext n
    exact (same_scalar x n (a := digit (0:ℤ_[p]) n) (b := 0)
      (by rw [digit_cast _ _ _ le_rfl,map_zero,Nat.cast_zero])).trans (zero_smul ℕ _)

theorem eval_nat (a : ℕ) (x : ModuleAt p M) (n : ℕ) :
    ((a : ℤ_[p]) • x : ModuleAt p M).val n = a • x.val n := by
  rw [eval_smul]
  exact same_scalar x n (by rw [digit_cast _ _ _ le_rfl,map_natCast])

/-- The kernel is exactly the p^n multiples, without a divisibility
hypothesis on the original group. Division is shift of a thread. -/
def tail (x : ModuleAt p M) (n : ℕ) (zero : x.val n = 0) : ModuleAt p M :=
  ⟨fun m => x.val (n+m),by
    constructor
    · exact zero
    · intro m; exact x.property.2 (n+m)⟩

theorem kernel (x : ModuleAt p M) (n : ℕ) :
    x.val n = 0 ↔ ∃ y : ModuleAt p M, (p : ℤ_[p])^n • y = x := by
  constructor
  · intro e
    refine ⟨tail x n e,?_⟩
    apply Subtype.ext; funext m
    rw [← Nat.cast_pow,eval_nat]
    change p^n • x.val (n+m) = x.val m
    rw [add_comm,drop]
  · rintro ⟨y,rfl⟩
    rw [← Nat.cast_pow,eval_nat,torsion]

variable {N : Type*} [AddCommGroup N]
def map (p : ℕ) [Fact p.Prime] (f : M →+ N) :
    ModuleAt p M →ₗ[ℤ_[p]] ModuleAt p N where
  toFun x := ⟨fun n => f (x.val n),by
    constructor
    · simp only [x.property.1,map_zero]
    · intro n; rw [← map_nsmul,x.property.2]⟩
  map_add' x y := by
    apply Subtype.ext; funext n; exact map_add f _ _
  map_smul' a x := by
    apply Subtype.ext; funext n; exact map_nsmul f _ _

def action {G : Type*} [Group G] (p : ℕ) [Fact p.Prime] (ρ : G →* AddMonoid.End M) :
    G →* Module.End ℤ_[p] (ModuleAt p M) where
  toFun g := map p (ρ g)
  map_one' := by rw [map_one]; rfl
  map_mul' g h := by rw [map_mul]; rfl

end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Tate
