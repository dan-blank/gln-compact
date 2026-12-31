import Reciprocity.RegularWeight.GaloisRepresentations.GaloisPoints.PointIdeals
import Reciprocity.RegularWeight.Statements.EndStatements.CompatibilityFromGenericity

open scoped Matrix Classical NumberField Pointwise
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField
open AutomorphyLiftingStatement hiding Pl
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (Cusp)
open FramedDeformation (CyclotomicTowerGroup)
set_option linter.unusedVariables false

noncomputable section
namespace NormFunctor
def IsGenericAt {p n : ℕ} [Fact p.Prime] (L : Fld) (P : Ideal Zb) (r : Rep n (Ol p)) : Prop :=
  ∀ T : Matrix (Fin n) (Fin n) (Ql p), (∀ g ∈ AutomorphyLiftingStatement.loc L P, T * (gen r g).val = eps p g • ((gen r g).val * T)) → T = 0
end NormFunctor
