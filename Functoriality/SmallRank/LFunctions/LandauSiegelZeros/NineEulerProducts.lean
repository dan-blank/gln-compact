import Functoriality.SmallRank.LFunctions.LandauSiegelZeros.GlobalStatement
import ForMathlib.Compatibility.MemLp
import Functoriality.SmallRank.AutomorphicForms.Temperedness.WeightZero
import Functoriality.SmallRank.LFunctions.SatoTate.ParameterWeights
import Functoriality.SmallRank.LFunctions.LandauSiegelZeros.Analysis
section
set_option backward.isDefEq.respectTransparency false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace CyclicBaseChange.L
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct SymmetricPowerDeduction.Loc
namespace AnalyticConductorInequalities
variable {k : Fld} [NumberField k]
theorem card_res (φ : Multiset (SymmetricPowerDeduction.RI × ℝ)) : Multiset.card (restrictRealParameterToComplex φ) = Multiset.card (ArtinSatoTate.wtP φ) := by
  induction φ using Multiset.induction_on with
  | empty => simp [restrictRealParameterToComplex, ArtinSatoTate.wtP]
  | cons a φ ih =>
    obtain ⟨a | a, x⟩ := a <;> simp_all [restrictRealParameterToComplex, ArtinSatoTate.wtP]
theorem card_inf (π : CF k) (un : π.f.Unitary) (τ : k →+* ℂ) : Multiset.card (π.f.inf τ) = π.rk := by
  simp only [Cusp.inf]
  split_ifs with hr hc
  · rw [pz, Multiset.card_map, card_res]; exact ArtinSatoTate.Wt.card_par (⟨π.1, π.2, un⟩ : UC k) _
  · rw [pz, Multiset.card_map]; exact CMBaseChange.ArchimedeanSeparation.card_complexParameter LocalCoefficients.locInf _ _
  · rw [antiholomorphicExponents, Multiset.card_map]; exact CMBaseChange.ArchimedeanSeparation.card_complexParameter LocalCoefficients.locInf _ _
end AnalyticConductorInequalities
end CyclicBaseChange.L
end
end
section
set_option backward.isDefEq.respectTransparency false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace CyclicBaseChange.L
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
namespace AnalyticConductorInequalities
variable {k : Fld} [NumberField k]
abbrev Phi (o π π' : CF k) : Fin 3 → CF k := ![o, π, π']
end AnalyticConductorInequalities
end CyclicBaseChange.L
end
end
