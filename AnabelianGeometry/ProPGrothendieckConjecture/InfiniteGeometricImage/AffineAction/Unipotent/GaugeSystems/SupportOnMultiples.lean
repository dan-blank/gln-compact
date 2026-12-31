import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.GaugeSystems.SeriesBoundedBelow

noncomputable section
namespace ProPGrothendieck.SO.A.U
open ProPGrothendieck.SO.P Matrix
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (κ : k) (w : Ω) {r m : ℕ}
local notation "𝔞" => Polynomial.aeval (scaledShift κ w)
end ProPGrothendieck.SO.A.U
