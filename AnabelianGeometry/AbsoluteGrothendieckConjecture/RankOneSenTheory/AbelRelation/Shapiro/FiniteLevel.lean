import AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.Shapiro.IntegralCoefficients
import AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateRankTwoLattice.FreeRankOneModule.TaylorCoefficientAction
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.CyclotomicTower.CyclotomicCharacterSurjective

noncomputable section

namespace AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅

open AbsoluteGrothendieck.HodgeTateRankTwoLattice.Gd AbsoluteGrothendieck.PolydiscTaylorSeries.Gd

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.J AbsoluteGrothendieck.MultivariableSenOperator.WeightOneAssembly MvPowerSeries
  Filter Topology Matrix

variable {p : ℕ} [Fact p.Prime]

theorem tors_eq_pt {h n : ℕ} {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ (p ^ n))
    {z : Fin h → ℂ_[p]} (hz : isTorsionPointOfLevel p n z) : ∃ k : Fin h → ZMod (p ^ n), z = levelTorsionPoint ζ k := by
  have : ∀ i, ∃ m : ℕ, ζ ^ m = 1 + z i := fun i => by
    obtain ⟨m, -, hm⟩ := hζ.eq_pow_of_pow_eq_one (hz i)
    exact ⟨m, hm⟩
  choose m hm using this
  refine ⟨fun i => (m i : ZMod (p ^ n)), funext fun i => ?_⟩
  unfold levelTorsionPoint rootOfUnityChar
  rw [ZMod.val_natCast, rootOfUnity_pow_mod_prime_pow hζ, hm]
  ring

end AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅
