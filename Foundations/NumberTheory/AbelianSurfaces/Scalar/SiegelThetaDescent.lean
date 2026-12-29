import Foundations.NumberTheory.AbelianSurfaces.Scalar.SiegelThetaAction

/-! Integral symplectic descent. Even shears preserve each column modulo
two. Reducing an odd coordinate against an even one cannot give a tie. -/
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Betti.ThetaDescent
open Matrix
noncomputable section

abbrev Mat := Four ℤ
def binary (M : Mat) := M.map (Int.castRingHom (ZMod 2))
def lift (M : Mat) := M.map (Int.castRingHom ℂ)

structure Bad (M : Mat) : Prop where
  sym : M ∈ symplecticGroup (Fin 2) ℤ
  level : binary M = 1
  fails : lift M ∉ thetaActions

theorem Bad.move {M : Mat} (bad : Bad M) {L R : Mat}
    (sym : L ∈ symplecticGroup (Fin 2) ℤ) (lv : binary L = 1)
    (inv : R * L = 1) (ok : lift R ∈ thetaActions) : Bad (L*M) := by
  refine ⟨(symplecticGroup _ _).mul_mem sym bad.sym,?_,?_⟩
  · rw [binary,Matrix.map_mul,show L.map _ = _ from lv,Matrix.one_mul]
    exact bad.level
  intro good
  apply bad.fails
  have law := thetaActions.mul_mem ok good
  unfold lift at law
  rw [← Matrix.map_mul,← Matrix.mul_assoc,inv,Matrix.one_mul] at law
  exact law

def up (B : IntegralPlane) : Mat := fromBlocks 1 B 0 1
def down (B : IntegralPlane) : Mat := fromBlocks 1 0 B 1

theorem Bad.up {M : Mat} (bad : Bad M) (B : IntegralPlane) (sym : Bᵀ = B)
    (lv : B.map (Int.castRingHom (ZMod 2)) = 0) : Bad (ThetaDescent.up B * M) := by
  have ev (i) : Even ((-B) i i) := by
    rw [Matrix.neg_apply]
    exact (ZMod.intCast_eq_zero_iff_even.mp (congrFun (congrFun lv i) i)).neg
  apply bad.move (R := ThetaDescent.up (-B))
  · rw [ThetaDescent.up,SymplecticGroup.fromBlocks_mem_iff]
    simp [sym]
  · rw [binary,ThetaDescent.up,fromBlocks_map,lv]
    simp [Matrix.map_one,Matrix.map_zero,fromBlocks_one]
  · simp [ThetaDescent.up,fromBlocks_multiply,fromBlocks_one]
  · rw [lift,ThetaDescent.up,fromBlocks_map,Matrix.map_one _ (map_zero _) (map_one _),
        Matrix.map_zero _ (map_zero _)]
    exact theta_translation _ (by rw [transpose_neg,sym]) ev

theorem Bad.down {M : Mat} (bad : Bad M) (B : IntegralPlane) (sym : Bᵀ = B)
    (lv : B.map (Int.castRingHom (ZMod 2)) = 0) : Bad (ThetaDescent.down B * M) := by
  apply bad.move (R := ThetaDescent.down (-B))
  · rw [ThetaDescent.down,SymplecticGroup.fromBlocks_mem_iff]
    simp [sym]
  · rw [binary,ThetaDescent.down,fromBlocks_map,lv]
    simp [Matrix.map_one,Matrix.map_zero,fromBlocks_one]
  · simp [ThetaDescent.down,fromBlocks_multiply,fromBlocks_one]
  · have ev (i) : Even (B i i) :=
      ZMod.intCast_eq_zero_iff_even.mp (congrFun (congrFun lv i) i)
    have h := thetaActions.mul_mem (thetaActions.mul_mem theta_inversion
      (theta_translation B sym ev)) (thetaActions.pow_mem theta_inversion 3)
    have eq : (fromBlocks 0 (-1) 1 0 : Four ℂ) ^ 3 = fromBlocks 0 1 (-1) 0 := by
      rw [pow_succ,sq]
      simp [fromBlocks_multiply]
    rw [eq] at h
    simp only [translationBlock,fromBlocks_multiply,Matrix.zero_mul,Matrix.mul_zero,
      Matrix.mul_neg,Matrix.one_mul,Matrix.mul_one,add_zero,zero_add,
      neg_neg] at h
    rw [lift,ThetaDescent.down,fromBlocks_map,Matrix.map_one _ (map_zero _) (map_one _),
        Matrix.map_zero _ (map_zero _),Matrix.map_neg _ (map_neg _)]
    exact h

theorem smaller (x y : ℤ) (diff : (x : ZMod 2) ≠ (y : ZMod 2)) (ne : y ≠ 0) :
    ∃ k : ℤ, (x + 2*k*y).natAbs < y.natAbs := by
  let t := x / (2*y)
  let r := x % (2*y)
  have lo : 0 ≤ r := Int.emod_nonneg _ (mul_ne_zero two_ne_zero ne)
  have hi : r < ((2*y).natAbs : ℤ) := Int.emod_lt _ (mul_ne_zero two_ne_zero ne)
  rw [Int.natAbs_mul] at hi
  have eq : x + 2*(-t)*y = r := by
    unfold r t
    rw [Int.emod_def]
    ring
  have gap : r ≠ (y.natAbs : ℤ) := by
    intro tie
    apply diff
    have e := congrArg (fun a : ℤ => (a : ZMod 2)) (eq.trans tie)
    rcases le_total 0 y with pos|neg
    · rw [Int.natCast_natAbs,abs_of_nonneg pos] at e
      simpa [show (2 : ZMod 2) = 0 by decide] using e
    · rw [Int.natCast_natAbs,abs_of_nonpos neg] at e
      simpa [show (2 : ZMod 2) = 0 by decide, ZMod.neg_eq_self_mod_two] using e
  rcases lt_or_gt_of_ne gap with small|large
  · exact ⟨-t,by rw [eq]; omega⟩
  change r < ((2*y.natAbs : ℕ) : ℤ) at hi
  rcases lt_or_gt_of_ne ne with neg|pos
  · refine ⟨-t+1,?_⟩
    rw [show x+2*(-t+1)*y = r+2*y by rw [← eq]; ring]
    omega
  refine ⟨-t-1,?_⟩
  rw [show x+2*(-t-1)*y = r-2*y by rw [← eq]; ring]
  omega

theorem Bad.levi {M : Mat} (bad : Bad M) (U : IntegralPlaneˣ)
    (hU : U.val.map (Int.castRingHom (ZMod 2)) = 1)
    (hV : (U⁻¹).val.map (Int.castRingHom (ZMod 2)) = 1) :
    Bad (fromBlocks U.val 0 0 (U⁻¹).valᵀ * M) := by
  apply bad.move (R := fromBlocks (U⁻¹).val 0 0 U.valᵀ)
  · rw [SymplecticGroup.fromBlocks_mem_iff,← transpose_mul (U⁻¹).val U.val,Units.inv_mul]
    simp
  · rw [binary,fromBlocks_map,Matrix.transpose_map,hU,hV]
    simp [Matrix.map_zero,fromBlocks_one]
  · rw [fromBlocks_multiply,← transpose_mul,Units.inv_mul]
    simp [fromBlocks_one]
  · rw [lift,fromBlocks_map,Matrix.transpose_map,Matrix.map_zero _ (map_zero _)]
    simpa only [leviBlock,inv_inv] using theta_levi U⁻¹

def shear (k : ℤ) : IntegralPlaneˣ where
  val := !![1,0;2*k,1]
  inv := !![1,0;-(2*k),1]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]

def slide (U : IntegralPlaneˣ) : Mat := fromBlocks U.val 0 0 (U⁻¹).valᵀ
def flipShear (k : ℤ) : IntegralPlaneˣ where
  val := (shear k).valᵀ
  inv := ((shear k)⁻¹).valᵀ
  val_inv := by rw [← transpose_mul,Units.inv_mul,transpose_one]
  inv_val := by rw [← transpose_mul,Units.mul_inv,transpose_one]

def cross (k : ℤ) : IntegralPlane := !![0,2*k;2*k,0]
def diagL (k : ℤ) : IntegralPlane := !![2*k,0;0,0]
def diagR (k : ℤ) : IntegralPlane := !![0,0;0,2*k]

theorem Bad.shear_moves {M : Mat} (h : Bad M) (k : ℤ) :
    Bad (slide (shear k) * M) ∧ Bad (slide (flipShear k) * M) := by
  constructor
  · apply h.levi
    all_goals
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [shear,show (2:ZMod 2) = 0 by decide]
  · apply h.levi
    all_goals
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [flipShear,shear,show (2:ZMod 2) = 0 by decide]

theorem Bad.paired {M : Mat} (h : Bad M) (k : ℤ) :
    (Bad (ThetaDescent.up (cross k) * M) ∧ Bad (ThetaDescent.down (cross k) * M)) ∧
    (Bad (ThetaDescent.up (diagL k) * M) ∧ Bad (ThetaDescent.down (diagL k) * M)) ∧
    (Bad (ThetaDescent.up (diagR k) * M) ∧ Bad (ThetaDescent.down (diagR k) * M)) := by
  have pair (B : IntegralPlane) (sym : Bᵀ = B) (lv : B.map (Int.castRingHom (ZMod 2)) = 0) :=
    And.intro (h.up B sym lv) (h.down B sym lv)
  refine ⟨pair (cross k) ?_ ?_,pair (diagL k) ?_ ?_,pair (diagR k) ?_ ?_⟩
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [cross,diagL,diagR,show (2:ZMod 2) = 0 by decide]

theorem minimum (P : Mat → Prop) (f : Mat → ℤ) (someM : ∃ M, P M) :
    ∃ M, P M ∧ ∀ N, P N → (f M).natAbs ≤ (f N).natAbs := by
  classical
  have ex : ∃ n, ∃ M, P M ∧ (f M).natAbs = n := by
    obtain ⟨M,h⟩ := someM
    exact ⟨_,M,h,rfl⟩
  obtain ⟨M,hM,e⟩ := Nat.find_spec ex
  exact ⟨M,hM,fun N hN => e.trans_le (Nat.find_min' ex ⟨N,hN,rfl⟩)⟩

/-- At a minimal odd pivot the even entry can be made exactly zero.
Otherwise the reverse shear strictly decreases that very pivot. -/
theorem eliminate {P : Mat → Prop} (Q : Mat → Prop) (f g : Mat → ℤ) {M : Mat}
    (mn : ∀ N, P N → (f M).natAbs ≤ (f N).natAbs)
    (par : ∀ N, P N → (f N : ZMod 2) ≠ (g N : ZMod 2))
    (step : ∀ k : ℤ, ∃ N, P N ∧ Q N ∧ f N = f M ∧ g N = g M + 2*k*f M ∧
      ∀ t : ℤ, ∃ W, P W ∧ f W = f N + 2*t*g N)
    (h : P M) (odd : (f M : ZMod 2) = 1) :
    ∃ N, P N ∧ Q N ∧ f N = f M ∧ g N = 0 := by
  have pos : f M ≠ 0 := by
    intro z
    rw [z,Int.cast_zero] at odd
    exact zero_ne_one odd
  obtain ⟨k,hk⟩ := smaller _ _ (par M h).symm pos
  obtain ⟨N,hN,hQ,same,eq,back⟩ := step k
  refine ⟨N,hN,hQ,same,?_⟩
  by_contra ne
  obtain ⟨t,ht⟩ := smaller _ _ (par N hN) ne
  obtain ⟨W,hW,w⟩ := back t
  rw [← eq] at hk
  rw [← w] at ht
  exact (mn W hW).not_gt (ht.trans hk)

abbrev x : Index := Sum.inl 0
abbrev y : Index := Sum.inl 1
abbrev z : Index := Sum.inr 0
abbrev w : Index := Sum.inr 1

theorem Bad.odd {M : Mat} (b : Bad M) (i : Index) : (M i i : ZMod 2) = 1 :=
  (congrFun (congrFun b.level i) i).trans (Matrix.one_apply_eq _)

theorem Bad.parity {M : Mat} (b : Bad M) {i j : Index} (ne : j ≠ i) :
    (M i i : ZMod 2) ≠ (M j i : ZMod 2) := by
  have zero : (M j i : ZMod 2) = 0 :=
    (congrFun (congrFun b.level j) i).trans (Matrix.one_apply_ne ne)
  rw [b.odd,zero]
  exact one_ne_zero

def First (M : Mat) := Bad M ∧ M y x = 0 ∧ M w x = 0 ∧ M z x = 0

theorem firstColumn (bad : ∃ M, Bad M) : ∃ M, First M := by
  let f := fun M : Mat => M x x
  obtain ⟨M,hM,mn⟩ := minimum Bad f bad
  have one : ∃ N, Bad N ∧ True ∧ f N = f M ∧ N y x = 0 := by
    refine eliminate (fun _ => True) f (fun N => N y x) mn
      (fun _ h => h.parity (by decide)) ?_ hM (hM.odd _)
    intro k
    let N := slide (shear k) * M
    have hN := (hM.shear_moves k).1
    refine ⟨N,hN,trivial,?_,?_,fun t => ⟨_,(hN.shear_moves t).2,?_⟩⟩
    all_goals
      simp [f,N,slide,shear,flipShear,x,y,Matrix.mul_apply,
        Fintype.sum_sum_type,Fin.sum_univ_two]
      <;> ring
  obtain ⟨N,hN,_,eqN,zeroN⟩ := one
  have minN : ∀ L, Bad L → (f N).natAbs ≤ (f L).natAbs := eqN.symm ▸ mn
  have two : ∃ L, Bad L ∧ L y x = 0 ∧ f L = f N ∧ L w x = 0 := by
    refine eliminate (fun L => L y x = 0) f (fun L => L w x) minN
      (fun _ h => h.parity (by decide)) ?_ hN (hN.odd _)
    intro k
    have hL := (hN.paired k).1.2
    simp only [x,y] at zeroN
    refine ⟨_,hL,?_,?_,?_,fun t => ⟨_,(hL.paired t).1.1,?_⟩⟩
    all_goals
      simp [f,up,down,cross,x,y,w,Matrix.mul_apply,Fintype.sum_sum_type,Fin.sum_univ_two,
        Matrix.one_apply,zeroN] <;> ring
  obtain ⟨L,hL,zeroL,eqL,last⟩ := two
  have minL : ∀ R, Bad R → (f L).natAbs ≤ (f R).natAbs := eqL.symm ▸ minN
  have three : ∃ R, Bad R ∧ (R y x = 0 ∧ R w x = 0) ∧ f R = f L ∧ R z x = 0 := by
    refine eliminate (fun R => R y x = 0 ∧ R w x = 0) f (fun R => R z x) minL
      (fun _ h => h.parity (by decide)) ?_ hL (hL.odd _)
    intro k
    have hR := (hL.paired k).2.1.2
    simp only [x,y,w] at zeroL last
    refine ⟨_,hR,?_,?_,?_,fun t => ⟨_,(hR.paired t).2.1.1,?_⟩⟩
    all_goals
      simp [f,up,down,diagL,x,y,w,z,Matrix.mul_apply,Fintype.sum_sum_type,Fin.sum_univ_two,
        Matrix.one_apply,zeroL,last] <;> ring
  obtain ⟨R,hR,⟨a,b⟩,_,c⟩ := three
  exact ⟨R,hR,a,b,c⟩


theorem secondColumn (bad : ∃ M, Bad M) : ∃ M, First M ∧ M w y = 0 := by
  let f := fun M : Mat => M y y
  obtain ⟨M,h,mn⟩ := minimum First f (firstColumn bad)
  have preserve (N : Mat) (hn : First N) (k : ℤ) :
      First (down (diagR k) * N) ∧ First (up (diagR k) * N) := by
    obtain ⟨b,v,u,t⟩ := hn
    simp only [x,y,z,w] at v u t
    refine ⟨⟨(b.paired k).2.2.2,?_⟩,⟨(b.paired k).2.2.1,?_⟩⟩
    all_goals simp [x,y,z,w,down,up,diagR,Matrix.mul_apply,Fintype.sum_sum_type,
      Fin.sum_univ_two,Matrix.one_apply,v,u,t]
  have result : ∃ N, First N ∧ True ∧ f N = f M ∧ N w y = 0 := by
    refine eliminate (fun _ => True) f (fun N => N w y) mn
      (fun _ hn => hn.1.parity (by decide)) ?_ h (h.1.odd _)
    intro k
    have hN := (preserve M h k).1
    refine ⟨_,hN,trivial,?_,?_,fun t => ⟨_,(preserve _ hN t).2,?_⟩⟩
    all_goals simp [f,y,w,down,up,diagR,Matrix.mul_apply,Fintype.sum_sum_type,
      Fin.sum_univ_two,Matrix.one_apply] <;> ring
  obtain ⟨N,b,_,_,e⟩ := result
  exact ⟨N,b,e⟩

theorem parabolic (A B D : IntegralPlane) (h : Bad (fromBlocks A B 0 D)) : False := by
  obtain ⟨_,sym,inv⟩ := SymplecticGroup.fromBlocks_mem_iff.mp h.sym
  simp only [transpose_zero,Matrix.zero_mul,sub_zero] at inv
  have left : Dᵀ * A = 1 := by
    rw [← transpose_transpose A,← transpose_mul,inv,transpose_one]
  have right : A * Dᵀ = 1 := mul_eq_one_comm.mp left
  let U : IntegralPlaneˣ := ⟨A,Dᵀ,right,left⟩
  let V := Dᵀ * B
  have symmetric : Vᵀ = V := by
    rw [show V = Dᵀ*B from rfl,transpose_mul,transpose_transpose,sym]
  have level : B.map (Int.castRingHom (ZMod 2)) = 0 := by
    ext i j
    exact (congrFun (congrFun h.level (Sum.inl i)) (Sum.inr j)).trans
      (Matrix.one_apply_ne (by simp))
  have even (i) : Even (V i i) := by
    have levelV : V.map (Int.castRingHom (ZMod 2)) = 0 := by
      rw [show V = Dᵀ*B from rfl, Matrix.map_mul,level,Matrix.mul_zero]
    exact ZMod.intCast_eq_zero_iff_even.mp (congrFun (congrFun levelV i) i)
  have product : fromBlocks A B 0 D = slide U * up V := by
    change _ = fromBlocks A 0 0 Dᵀᵀ * fromBlocks 1 (Dᵀ * B) 0 1
    rw [transpose_transpose,fromBlocks_multiply,← Matrix.mul_assoc A,right]
    simp
  apply h.fails
  rw [lift,product,Matrix.map_mul,slide,up,fromBlocks_map,fromBlocks_map,
    Matrix.transpose_map,Matrix.map_zero _ (map_zero _),Matrix.map_one _ (map_zero _) (map_one _)]
  exact thetaActions.mul_mem (theta_levi U) (theta_translation V symmetric even)

theorem no_bad : ¬ ∃ M, Bad M := by
  intro bad
  obtain ⟨M,⟨b,a10,c10,c00⟩,c11⟩ := secondColumn bad
  let A : IntegralPlane := M.submatrix Sum.inl Sum.inl
  let B : IntegralPlane := M.submatrix Sum.inl Sum.inr
  let C : IntegralPlane := M.submatrix Sum.inr Sum.inl
  let D : IntegralPlane := M.submatrix Sum.inr Sum.inr
  have odd : A 0 0 ≠ 0 := by
    intro hz
    have e := b.odd x
    change M x x = 0 at hz
    rw [hz,Int.cast_zero] at e
    exact zero_ne_one e
  have eq : M = fromBlocks A B C D := by
    ext i j
    cases i <;> cases j <;> rfl
  rw [eq] at b
  have pair := (SymplecticGroup.fromBlocks_mem_iff.mp b.sym).1
  change A 1 0 = 0 at a10
  change C 1 0 = 0 at c10
  change C 0 0 = 0 at c00
  change C 1 1 = 0 at c11
  have h := congrFun (congrFun pair 0) 1
  simp only [Matrix.mul_apply,Fin.sum_univ_two,transpose_apply,a10,c00,c10,
    zero_mul,add_zero] at h
  have c01 := (mul_eq_zero.mp h).resolve_left odd
  have clear : C = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [c00,c01,c10,c11]
  rw [clear] at b
  exact parabolic A B D b

/-- Every integral symplectic matrix congruent to the identity modulo two
acts on the fourth power with the weight-two multiplier. -/
theorem principal_two (M : Mat) (sym : Mᵀ * Matrix.J (Fin 2) ℤ * M = Matrix.J (Fin 2) ℤ)
    (level : binary M = 1) : lift M ∈ thetaActions := by
  by_contra bad
  exact no_bad ⟨M,SymplecticGroup.mem_iff'.mpr sym,level,bad⟩

#print axioms principal_two
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Betti.ThetaDescent
