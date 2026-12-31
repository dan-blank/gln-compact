import Functoriality.SmallRank.Statements.SolubleTransfers.NonNormalExtensions
import Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.Statement
import Reciprocity.FontaineMazur.Automorphy.Statement

open NumberField Polynomial

namespace FontaineMazurTheory

def EllipticCurvesAreModular (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ (W : WeierstrassCurve F) [W.IsElliptic], ∃ π : RamanujanSelberg.RealIsobaricSum F, π.Unitary ∧
    ∀ v, TotallyRealModularity.Good W v → π.HasIsobaricSatakeParameters v (X ^ 2 - C ((TotallyRealModularity.a W v : ℂ) / (√(TotallyRealModularity.q v) : ℝ)) * X + 1 : ℂ[X]).roots

end FontaineMazurTheory
