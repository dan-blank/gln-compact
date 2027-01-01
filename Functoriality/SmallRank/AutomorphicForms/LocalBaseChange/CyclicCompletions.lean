import Functoriality.SmallRank.AutomorphicForms.LocalBaseChange.Statement
import Functoriality.SmallRank.ClassFieldTheory.Reciprocity.HerbrandQuotients
import Functoriality.SmallRank.AutomorphicForms.LocalBaseChange.IteratedInduction
import Functoriality.SmallRank.AutomorphicForms.GeneralLinearGroups.RankinSelberg
import Functoriality.SmallRank.PadicGroups.LocalLanglands.GaloisTransport
import Functoriality.SmallRank.GaloisRepresentations.Basics.SatakeClasses
import Functoriality.SmallRank.PadicGroups.UnitaryGeneric.ExponentBound
import Functoriality.SmallRank.AutomorphicForms.GeneralLinearGroups.StrongMultiplicityOne
import Functoriality.SmallRank.AutomorphicForms.LocalComponents.RealStandardModules
section
open NumberField Matrix Filter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepresentationsGL.ShintaniLocalBaseChange
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo)
open WeilDeligneTheory SymmetricPowerDeduction.Loc Lc CharactersWithLocalConditions AutomorphyLiftingStatement BadulescuRenardClassification Loc
def InducedCuspidalComponentsUnitary : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (Q : IC K n), 0 < n →
  (∀ v, LocalHarmonicAnalysis.Ms.Un (Q.loc v).π) ∧ (∀ w X, Q.IsRealPlaceComponent w X → IsIrreducibleAdmissibleLieKModule X) ∧ ∀ w X, Q.IsComplexPlaceComponent w X → IsIrreducibleAdmissibleLieKModule X
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
variable (R : ArchimedeanGLClassification) (F : FlathTheorem) (I : T.LocInf) (A : InducedCuspidalComponentsUnitary) (Q : IC K n) (hn : 0 < n)
include R F I A hn
omit R F I A hn
abbrev ng : Multiset (ℤ × ℂ) →+ Multiset (ℤ × ℂ) := Multiset.mapAddMonoidHom fun a => (-a.1, a.2)
theorem conjParameter_restrictRealToComplex (φ) : ng (restrictRealParameterToComplex φ) = restrictRealParameterToComplex φ := by
  simp only [restrictRealParameterToComplex, Multiset.coe_mapAddMonoidHom, Multiset.map_bind]
  refine Multiset.bind_congr fun a _ => ?_
  obtain ⟨c | c, x⟩ := a
  · simp
  · simpa using Multiset.pair_comm _ _
theorem res_sum {I : Type} (s : Finset I) (f : I → _) : restrictRealParameterToComplex (∑ i ∈ s, f i) = ∑ i ∈ s, restrictRealParameterToComplex (f i) :=
  map_sum (⟨⟨restrictRealParameterToComplex, rfl⟩, fun _ _ => Multiset.add_bind _ _ _⟩ : _ →+ _) f s
end AutomorphicRepresentationsGL.ShintaniLocalBaseChange
end
end
