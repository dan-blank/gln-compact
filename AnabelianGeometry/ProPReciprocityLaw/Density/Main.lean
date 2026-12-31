import AnabelianGeometry.ProPReciprocityLaw.Density.BigAtCharacter
import AnabelianGeometry.ProPReciprocityLaw.Density.Clifford
import AnabelianGeometry.ProPReciprocityLaw.Density.InvariantSupport
import AnabelianGeometry.ProPReciprocityLaw.Density.Assembly
import AnabelianGeometry.ProPReciprocityLaw.Density.Levels
import AnabelianGeometry.ProPReciprocityLaw.Density.Magnus
import AnabelianGeometry.ProPReciprocityLaw.Density.Monsky
import AnabelianGeometry.ProPReciprocityLaw.Density.Tate


namespace MainClauses.AnabelianReciprocity.ProP.Density
open Filter

theorem localBigMonodromy (density : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → LocalDensity p) :
    LocalBigMonodromy := fun p _ _ _ _ _ _ _ _ _ _ hp hX =>
  hasBigMonodromy_of_steps hX (tateInertia p) (monsky hX.surface) (invariantSupport hX.surface hp)
    (magnusTrace hX.surface (le_trans (by decide) hX.six_le)) clifford (bigAtCharacter (density p hp) hX)

end MainClauses.AnabelianReciprocity.ProP.Density
