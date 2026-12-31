import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part01
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part02.Part17
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.ClopenClassStatements

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.P
open Filter Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension
open scoped Classical
section
variable {Q X A : Type} [Group Q] [MulAction Q X] [CommGroup A]
def M2c (F : Q → X → A) : Prop := ∀ g h x, F (g * h) x = F g x * F h (g⁻¹ • x)
variable {F G : Q → X → A} (f : M2c F)
include f
end
variable {p : ℕ} [Fact p.Prime] {Y : Su p} {r : ℕ} (S : CuspidalExtension.ProPSurfaceGroup p 1 (r + 1) Y.Q)
end ProPGrothendieck.CurveTowers.A.P
