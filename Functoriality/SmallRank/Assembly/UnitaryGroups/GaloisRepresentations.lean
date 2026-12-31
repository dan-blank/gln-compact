import Functoriality.SmallRank.Assembly.UnitaryGroups.DefiniteGroup
import Functoriality.SmallRank.TraceFormula.FundamentalLemma.HermitianSpaces
import Functoriality.SmallRank.TraceFormula.UnitaryClasses.SignPatterns
import Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.ModelOverSubfield
namespace UnitaryTraceFormula
theorem localInputs : LocalInputs₃ := in0 unitOrbitalIntegralBasics_holds
theorem locc' : ConjugatePlaceComponent := conjugatePlaceComponent_of_local unitOrbitalIntegralBasics_holds
theorem fs' : SupercuspidalCongruences := fs unitOrbitalIntegralBasics_holds
theorem seed' : Seed := seed localInputs
namespace SpectralExpansionConsequences
variable (s : TwistedSpectralExpansion)
include s
theorem in1 : SpectralInputs := DefiniteGroupConsequences.in1 unitOrbitalIntegralBasics_holds fl rationalClassesInAdelicClass_holds s
theorem key : Key := DefiniteGroupConsequences.key unitOrbitalIntegralBasics_holds fl rationalClassesInAdelicClass_holds s
theorem up : Up := DefiniteGroupConsequences.up unitOrbitalIntegralBasics_holds fl rationalClassesInAdelicClass_holds s
theorem down : Down := DefiniteGroupConsequences.down unitOrbitalIntegralBasics_holds fl rationalClassesInAdelicClass_holds s
theorem ev2 : EvenRankOccurrence := DefiniteGroupConsequences.ev2 unitOrbitalIntegralBasics_holds fl rationalClassesInAdelicClass_holds s
theorem galC : GaloisRepresentationsOfCuspForms := (DefiniteGroupConsequences.galois_dual_and_conj unitOrbitalIntegralBasics_holds fl rationalClassesInAdelicClass_holds s).2
theorem galW : WeakGaloisRepresentationsOfCuspForms := DefiniteGroupConsequences.galW unitOrbitalIntegralBasics_holds fl rationalClassesInAdelicClass_holds s
theorem galoisTotallyRealSelfDual₂ : GaloisTotallyRealSelfDual := DefiniteGroupConsequences.galoisTotallyRealSelfDual_definite unitOrbitalIntegralBasics_holds fl rationalClassesInAdelicClass_holds s
theorem upIrr : UpIrr := DefiniteGroupConsequences.upIrr unitOrbitalIntegralBasics_holds fl rationalClassesInAdelicClass_holds s
theorem galoisPrincipalSeriesSplit₂ : GaloisPrincipalSeriesSplit := DefiniteGroupConsequences.galoisPrincipalSeriesSplit_definite unitOrbitalIntegralBasics_holds fl rationalClassesInAdelicClass_holds s
theorem galDall : GaloisDefiniteAllForms := DefiniteGroupConsequences.galDall unitOrbitalIntegralBasics_holds fl rationalClassesInAdelicClass_holds s
theorem galWeak : GalWeak := galWeak_of (galW s)
theorem galWeakB : ConjSelfDualGaloisRep.GalWeak := galWeakB_of (galW s)
theorem galWeakTR : GaloisRepSelfDualTotallyReal := galWeakTR_of (galoisTotallyRealSelfDual₂ s)
end SpectralExpansionConsequences
end UnitaryTraceFormula
