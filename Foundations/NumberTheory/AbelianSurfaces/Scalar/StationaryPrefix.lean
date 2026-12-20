/- Ravel Project, various models
One fixed pair of literal occurrences reads the entire tower, with
varying arithmetic precision. Identify its exact geometric image. -/
import Foundations.NumberTheory.AbelianSurfaces.Scalar.FixedPrefix
import Foundations.NumberTheory.AbelianSurfaces.Scalar.ArithmeticExponent
namespace Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
open PisotSpec PisotSpec.AdelicSadic Betti CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
noncomputable section
variable {n p : ℕ} [Fact p.Prime] (F : AdelicSadic.Family n) (a : F.ι) (i : Fin n)

theorem cofinal_color {I : Type*} [Finite I] (f : ℕ → I) :
    ∃ j, ∀ k, ∃ l ≥ k, f l = j := by
  classical
  let := Fintype.ofFinite I
  by_contra! h
  choose N hN using h
  let m := Finset.univ.sup N
  exact hN (f m) m (Finset.le_sup (f:=N) (Finset.mem_univ _)) rfl

theorem stationary_decoder (hn : 2 ≤ n) :
    ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], (p : ℤ) ∣ F.mat.det →
    ∃ (s : ℕ) (c : ℤ_[p]), (F.mat.det : ℤ_[p])*c = (p:ℤ_[p])^s ∧ ∀ w : List F.ι, N ≤ w.length →
    ∃ (b : Fin n) (pair : matchingIndices ((F.block w).img i)) (l : ℕ → ℕ) (B : ℕ → ℤ),
    placedPair F i w pair ∧ ∀ k, k ≤ l k ∧
    ∀ (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
      (d : FirstLevel A p) (m : ℕ) (u : Index → Integral A p),
      B k • prefixTable F a i A d s c m (l k) w u b pair =
        projectOrbit A d.basis (principalFrame A d.basis) m (strand A u k) := by
  classical
  obtain ⟨N,h⟩ := fixed_prefix_decoder F a i hn
  refine ⟨N,?_⟩
  intro p hp bad
  obtain ⟨s,c,scale,dec⟩ := h p bad
  refine ⟨s,c,scale,fun w hw => ?_⟩
  choose b D hit using dec
  choose pair placed eq using fun k => hit k w hw
  have : Finite (matchingIndices ((F.block w).img i)) := by
    unfold matchingIndices
    infer_instance
  obtain ⟨⟨r,t⟩,ht⟩ := cofinal_color (fun k => (b k,pair k))
  choose l hl color using ht
  have loc := placed (l 0)
  rw [show pair (l 0) = t from congrArg Prod.snd (color 0)] at loc
  refine ⟨r,t,l,fun k => (p:ℤ)^(l k-k)*D (l k),loc,fun k => ⟨hl k,?_⟩⟩
  intro A _ _ _ d m u
  have e := eq (l k) A d m u
  rw [show b (l k) = r from congrArg Prod.fst (color k),
      show pair (l k) = t from congrArg Prod.snd (color k)] at e
  rw [mul_smul,e,← map_zsmul,← Int.natCast_pow,natCast_zsmul]
  exact congrArg _ (by simpa only [Nat.add_sub_of_le (hl k)] using strand_drop A u (l k-k) k)

variable (A : Variety) [GrpObj A] [IsProper A.hom] [GeometricallyIntegral A.hom]
  (d : FirstLevel A p)
local notation "H" => principalFrame A d.basis
local notation "Q" => projectOrbit A d.basis (H)
local notation "Y" => principalOrbit A d

theorem strand_image (m k : ℕ) :
    Set.range (fun u : Index → Integral A p => (Q) (m+k) (strand A u k)) =
      (lost A d m k : Set _) := by
  ext y
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨strand A u k,strand_kill A u k,rfl⟩
  · intro hy
    obtain ⟨T,e⟩ := loss_lifts A d m k
    exact ⟨T ⟨y,hy⟩,e _⟩

theorem stationary_kernel (hn : 2 ≤ n) (bad : (p : ℤ) ∣ F.mat.det)
    (sc : scalarEndomorphisms A) :
    ∃ (N M r s : ℕ) (c : ℤ_[p]), (r = 0 ↔ uniformFrames A d.basis) ∧
      (r = 0 ∨ 3 ≤ r) ∧ r ≤ 15 ∧
      ∀ w : List F.ι, N ≤ w.length →
      ∃ (b : Fin n) (pair : matchingIndices ((F.block w).img i)) (l : ℕ → ℕ) (B : ℕ → ℤ),
      ∀ k m : ℕ,
        let R := Set.range (fun u : Index → Integral A p =>
          B k • prefixTable F a i A d s c (m+k) (l k) w u b pair)
        (∀ x, x ∈ R ↔ ∀ f : (Y) (m+k) ⟶ (Y) m, ∀ [IsMonHom f], quotientReading A d f x = 0) ∧
        (M ≤ m → Nat.card R = p^(r*k)) := by
  obtain ⟨N,h⟩ := stationary_decoder F a i hn
  obtain ⟨s,c,_,dec⟩ := h p bad
  obtain ⟨M,r,hr,g⟩ := exact_growth A d
  obtain ⟨_,alt,cap⟩ := exponent_balance A d M r g
  refine ⟨N,M,r,s,c,hr,alt,cap,fun w hw => ?_⟩
  obtain ⟨b,t,l,B,_,eq⟩ := dec w hw
  refine ⟨b,t,l,B,fun k m => ?_⟩
  intro R
  have image : R = (lost A d m k : Set _) := by
    rw [← strand_image]
    exact congrArg Set.range (funext ((eq k).2 A d (m+k)))
  rw [image]
  exact ⟨fun x => (common_loss A d sc m k x).symm,fun hm => g m hm k⟩
end
end Foundations.NumberTheory.AbelianSurfaces.Scalar.Surface
