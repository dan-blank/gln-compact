import AnabelianGeometry.CoveringTowers.Cyclic.BrauerCharts
import AnabelianGeometry.CoveringTowers.Exact.Twist.General
import AnabelianGeometry.CoveringTowers.Exact.Twist.Mass
import AnabelianGeometry.CoveringTowers.Exact.Twist.Sign


namespace MainClauses.AnabelianReciprocity.Tower.Exact.Twist

theorem equalityStep {p g : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G}
    {Φ : Extension (SurfaceGroup p g) G} (h : Setting ρ Φ) (hc : ClassStep ρ Φ) : EqualityStep ρ Φ :=
  fun hg ha hm V hV hw N _ hN =>
    Sign.eq_of_residual hV.toIsIntegralOn (isIntegralOn_homologyTrace h) hm hw hN
      (Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt)
      ((eventually_isGeneral ρ Φ).mono fun e he => massStep h hc hg ha V hV e he N hN)

end MainClauses.AnabelianReciprocity.Tower.Exact.Twist
