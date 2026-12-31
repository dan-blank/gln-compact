import AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.CoordinateNorm.Scaling
import AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.LineCoordinates.ExponentialSize

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.CoordinateNorm
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.L0 MvPowerSeries
noncomputable section

theorem nu_nu (p : ℕ) [Fact p.Prime] (_ : IndependenceStatement p) : CoordinateNormProperties p := by
  intro CC _ _ _ _ _ io m h β Q r hL hG
  refine ⟨nu_eq_gauss Q hL hG, fun hG' f hf => ?_,
    fun y y' i0 hy => LineCoordinates.c1_nu_lt Q hL hG (nu_eq_gauss Q hL hG) y y' i0 hy,
    fun y k hy => LineCoordinates.c1_nu_rho Q hL hG y k hy, fun h' β' hb _ => isMultiplicativeSpectralNorm_nu_sublattice Q hL hG hb⟩
  obtain ⟨a, b⟩ := nu_sc Q hL hG 1 hG' f hf
  exact ⟨a, b, coordSubst_scale_one Q f⟩

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.CoordinateNorm
