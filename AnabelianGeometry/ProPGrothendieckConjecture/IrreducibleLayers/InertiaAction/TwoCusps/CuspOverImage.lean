import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Statements.TwoCusps
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.Hall
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Assembly.Part02
import AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Assembly.PadicLogarithm
import AnabelianGeometry.ProPGrothendieckConjecture.KummerCharacters.Statements
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImage.Normaliser
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImage.CountableSubfield
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImage.FiniteSetOrbit
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImage.ContinuousAutomorphisms
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImage.FiniteIndex
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImage.DifferenceQuotients
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImage.MovedCharacter
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImage.ExtensionOfConstants
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImage.ActionNearIdentity
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OneFibre.Main
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImage.PowersTendToIdentity
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImage.OpenNormalSubgroup
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HigherDimensionalBase.Main
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.Splitting.OpenComplement
import AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Assembly.PullbackReduction

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.T
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {Y : HyperbolicMarkedExtension p g n} (V : Up Y)
variable (i : Fin n) (x : Multiplicative ℤ_[p] →ₜ* V.P)
def IsCuspOverImage : Prop := (∀ s, V.A.φ (x s) = Y.M.S.c i s) ∧ ∃ w, ∀ s, x s = w * V.A.N.S.c i.castSucc s * w⁻¹
variable {V i x} (h : IsCuspOverImage V i x)
include h
variable {G : Subgroup Y.E} (m : ∀ e, e ∈ G ↔ ∀ t, KernelConj Y.M e (Y.M.S.c i (ofAdd t)) = Y.M.S.c i (ofAdd (Y.χ (Y.M.π e) * t)))
include m
end ProPGrothendieck.MarkedExtensions₂.T
