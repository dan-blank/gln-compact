import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CharacterVarieties.Part06

noncomputable section
namespace ProPGrothendieck.CharacterVariety
open AbsoluteGrothendieck.MultivariableSenOperator.Stmt MvPowerSeries ProPGrothendieck.IR ProPGrothendieck.VirtuallySolubleAction Submodule Module Matrix
open AbsoluteGrothendieck.IwasawaAlgebraModules (th)
open scoped MvPowerSeries.WithPiTopology Classical
variable {p : ℕ} [hp : Fact p.Prime] {h : ℕ} {ev : padicIntMvPowerSeries p h →+* ℂ_[p]} {D : DerivationFamily p h} {g : (Fin h → ℤ_[p]) ≃ₗ[ℤ_[p]] (Fin h → ℤ_[p])} {σ : padicIntMvPowerSeries p h ≃+* padicIntMvPowerSeries p h} {ι : ℂ_[p] →+* ℂ} {Q : ℚ}
theorem dual_eq_sum_smul_proj (x : Dual ℤ_[p] (Fin h → ℤ_[p])) : x = ∑ i, x (Pi.single i 1) • LinearMap.proj i := LinearMap.pi_ext' fun i => LinearMap.ext_ring (by simp [Pi.single_apply])
end ProPGrothendieck.CharacterVariety
