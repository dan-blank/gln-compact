import AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.Statements.HodgeTateGammaModules

namespace AbsoluteGrothendieck.SenOperatorRankOne.A

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.GaloisActionOnSeries AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Comp AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenOperatorRankOne.MultiplicativeGroupInstance MvPowerSeries

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem cyclotomicCharPadicInt_mul (σ τ : AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicInertiaSubgroup p) :
    cyclotomicCharPadicInt p (σ * τ) = cyclotomicCharPadicInt p σ * cyclotomicCharPadicInt p τ := by
  simp [cyclotomicCharPadicInt]

theorem isOneModPow_iff_mem_closedBall (m : ℕ) (a : ℤ_[p]) :
    isOneModPow p m a ↔ a ∈ Metric.closedBall (1 : ℤ_[p]) ((p : ℝ) ^ (-(m : ℤ))) := by
  rw [Metric.mem_closedBall, dist_eq_norm, PadicInt.norm_le_pow_iff_mem_span_pow,
    Ideal.mem_span_singleton]
  rfl

theorem gam_open (m : ℕ) : IsOpen {σ : AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicInertiaSubgroup p | isOneModPow p m (cyclotomicCharPadicInt p σ)} := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h := (IsUltrametricDist.isOpen_closedBall (1 : ℤ_[p])
    (zpow_pos hp (-(m : ℤ))).ne').preimage (rankOneBaseCp p).chi_cont
  convert h using 1
  ext σ
  exact isOneModPow_iff_mem_closedBall p m _

def chiCongruenceSubgroup (m : ℕ) : Subgroup (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicInertiaSubgroup p) where
  carrier := {σ | isOneModPow p m (cyclotomicCharPadicInt p σ)}
  one_mem' := by simp [isOneModPow, cyclotomicCharPadicInt]
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, cyclotomicCharPadicInt_mul] at *
    have : cyclotomicCharPadicInt p a * cyclotomicCharPadicInt p b - 1 =
        cyclotomicCharPadicInt p a * (cyclotomicCharPadicInt p b - 1) + (cyclotomicCharPadicInt p a - 1) := by ring
    rw [isOneModPow, this]
    exact dvd_add (Dvd.dvd.mul_left hb _) ha
  inv_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at *
    have hu : cyclotomicCharPadicInt p a⁻¹ * cyclotomicCharPadicInt p a = 1 := by
      rw [← cyclotomicCharPadicInt_mul, inv_mul_cancel]; simp [cyclotomicCharPadicInt]
    have : cyclotomicCharPadicInt p a⁻¹ - 1 = -(cyclotomicCharPadicInt p a⁻¹ * (cyclotomicCharPadicInt p a - 1)) := by
      rw [mul_sub, hu]; ring
    rw [isOneModPow, this]
    exact (Dvd.dvd.mul_left ha _).neg_right

end

end AbsoluteGrothendieck.SenOperatorRankOne.A
