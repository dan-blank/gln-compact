import ArtinConjecture.AllFields.PatchedComplexes.PatchedChains.Assembly
import ArtinConjecture.AllFields.PatchedComplexes.PatchedChains.Main
import ArtinConjecture.AllFields.SphereSpectrum.PatchedLimit.Main
import ArtinConjecture.AllFields.SphereSpectrum.Towers
import ArtinConjecture.AllFields.GammaSpaces.Equivariant.Trace
import ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.Lefschetz.Main
import ArtinConjecture.AllFields.Assembly.OrdinaryHomologyTameLevel
import ArtinConjecture.AllFields.Assembly.Generic
import ArtinConjecture.AllFields.GaloisPoints.FramedLifting.Main
import ArtinConjecture.AllFields.GaloisPoints.FlagPaths.PointLift
import ArtinConjecture.AllFields.Assembly.UnitRank
import ArtinConjecture.AllFields.Assembly.Support.CohenMacaulayPoint
import ArtinConjecture.AllFieldsProofs.Statements.SatoTate.Lemmas
import ArtinConjecture.AllFieldsProofs.Statements.MainTheorem.Defs
import ArtinConjecture.AllFields.Assembly.ConstantLimitField
namespace ArtinAllFields.Top
open ArtinSoluble
section
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {W : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W] {κ : Pat.KroneckerClassFamily E W}

theorem traceCongruence (odd : p ≠ 2) (k : Type) [Field k] [IsAlgClosed k] [CharP k p] : Tr.TraceCongruence p k :=
  Tr.TraceOperator.congruence (GammaSpaceModel.traceOperator p k odd) odd

theorem isReal (s : κ.Std) : CyclicPatchedModules.IsReal (Pat.real κ) (Pat.real κ).toEnds.theory :=
  (Pat.real_imports (κ := κ) s).isReal (GaloisLifts.HasLadders.hasTowers s.hasLadders (Pat.real_imports (κ := κ) s)) traceCongruence

theorem partIII (s : κ.Std) : (Pat.real κ).toEnds.theory.EisensteinDivisorTheorem := Theory.partIII (isReal s).partI (isReal s).partII (isReal s).moves
end

end ArtinAllFields.Top
