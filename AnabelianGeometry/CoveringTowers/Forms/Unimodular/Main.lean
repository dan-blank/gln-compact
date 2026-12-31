import AnabelianGeometry.CoveringTowers.Forms.Unimodular.Splitting
import AnabelianGeometry.CoveringTowers.Lefschetz.Main


namespace MainClauses.AnabelianReciprocity.Tower.Forms

variable {p g : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G}
  {X : Level p g 1 G}

theorem unimodularStep (h : Standing ρ X) : UnimodularStep ρ X := fun L =>
  Unimodular.isUnimodular (lefschetzStep h L) h

end MainClauses.AnabelianReciprocity.Tower.Forms
