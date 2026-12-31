import Functoriality.SmallRank.AutomorphicForms.FourierExpansion.PartialWhittaker
import Functoriality.SmallRank.PadicGroups.SmoothRepresentations.SchurLemmaHeisenberg
import Functoriality.SmallRank.HarmonicAnalysis.WeilRepresentation.GroupChunk
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Pointwise
open scoped ENNReal NNReal ComplexConjugate
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.PoissonWeilSplitting
open SymplecticTransfer AdelicSymplecticBasics LocalHarmonicAnalysis.Red LocalHarmonicAnalysis.Four WhittakerFunctionals SymplecticTransfer.AdelicThetaCover
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
abbrev H (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (S0 : Finset (Pl F)) (n : ℕ) := Multiplicative (X F S0 n)
instance : MeasurableSpace (H F S0 n) := borel _
instance : BorelSpace (H F S0 n) := ⟨rfl⟩
instance : LocallyCompactSpace (H F S0 n) := inferInstanceAs (LocallyCompactSpace (X F S0 n))
instance : SecondCountableTopology (H F S0 n) := inferInstanceAs (SecondCountableTopology (X F S0 n))
instance : T2Space (H F S0 n) := inferInstanceAs (T2Space (X F S0 n))
variable {ψ : GlobalAddCharacter F S0} {C : SemilocalMetaplecticCovers ψ n} {M : Mps ψ n}
end LocalHarmonicAnalysis.PoissonWeilSplitting
