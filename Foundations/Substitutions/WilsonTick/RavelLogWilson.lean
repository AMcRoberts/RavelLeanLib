import Foundations.Substitutions.WilsonTick.RavelLogWick

/-! # Wilson application of the logarithmic interval argument -/
namespace Foundations.Substitutions.WilsonTick.CloverSplit
open MeasureTheory Filter Topology YangMills YangMills.Hierarchy LogTrace
noncomputable section

variable {g : GaugeGroup} {slope : ℝ} {m o : ℕ → ℕ}
  {F : Bool → ℕ → ℝ → ℝ} {G : Bool → ℝ → ℝ}
  {ρ τ : Measure ℝ} {a L : ℕ → ℝ}

theorem scale_coefficients (hg : g.IsSimple) (hs : 0 < slope)
    (S : Joint g slope m o F G) (hr : Represents (G true) ρ) (ht : Represents (G false) τ)
    (ha : Tendsto a atTop atTop) (hl : Tendsto L atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ A B : ℝ, A+B ≤ 1 ∧
      Coefficient ρ (a ∘ φ) (L ∘ φ) A ∧ Coefficient τ (a ∘ φ) (L ∘ φ) B ∧
      Coefficient (ρ+τ) (a ∘ φ) (L ∘ φ) (A+B) := by
  obtain ⟨_,_,_,_,cap,_⟩ := split_total hg hs S hr ht
  obtain ⟨c,r,_,_,_,br,_⟩ := hr
  obtain ⟨d,t,_,_,_,bt,_⟩ := ht
  exact paired r c br t d bt cap ha hl

theorem wick_forces_zero (hg : g.IsSimple) (hs : 0 < slope)
    (S : Joint g slope m o F G) (b : Bool)
    {terms : List (ℂ × Track)} (agree : G b =ᶠ[Wick.past] fun t => (wickProfile terms t).re) :
    Tendsto (fun t => zoomWeight t * G b t) Wick.past (𝓝 0) :=
  wick_decay (fun _ h => (limit_order S b hs h le_rfl).1)
    (fun _ hx _ _ le => (limit_order S b hs hx le).2)
    (fun _ h fit => limit_cap S b h fit hg hs) agree

theorem sector_nonfree (hs : 0 < slope)
    (S : Joint g slope m o F G) (b : Bool) (hr : Represents (G b) ρ)
    (ha : Tendsto a atTop atTop) (hl : Tendsto L atTop atTop)
    {A : ℝ} (coeff : Coefficient ρ a L A) (pos : 0 < A) (terms : List (ℂ × Track)) :
    ¬ G b =ᶠ[Wick.past] fun t => (wickProfile terms t).re := by
  obtain ⟨c,n,_,_,e,cap,_⟩ := hr
  have base := coeff.2 1 zero_lt_one
  rw [density_read _ zero_lt_one,one_pow,div_one] at base
  rw [show profile ρ 1 = LogTrace.read ρ from funext fun x => by simp [profile,LogTrace.read]] at base
  intro h
  have eq : energyRead ρ =ᶠ[Wick.past] fun t => (wickProfile terms t).re := by
    filter_upwards [self_mem_nhdsWithin,h] with t ht he
    exact (e t ht).symm.trans he
  have non (t : ℝ) (h : 0 < t) : 0 ≤ energyRead ρ t := by
    rw [← e t h]; exact (limit_order S b hs h le_rfl).1
  have down : AntitoneOn (energyRead ρ) (Set.Ioi 0) := by
    intro x hx y hy le
    rw [← e x hx,← e y hy]; exact (limit_order S b hs hx le).2
  exact positive_mean_excludes non down cap (cont n c) ha hl pos base terms eq

end
end Foundations.Substitutions.WilsonTick.CloverSplit

#print axioms Foundations.Substitutions.WilsonTick.CloverSplit.scale_coefficients
#print axioms Foundations.Substitutions.WilsonTick.CloverSplit.wick_forces_zero
#print axioms Foundations.Substitutions.WilsonTick.CloverSplit.sector_nonfree
