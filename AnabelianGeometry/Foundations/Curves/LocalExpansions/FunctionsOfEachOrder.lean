import AnabelianGeometry.Foundations.Curves.GenericPoint.RiemannRochSpaces
import AnabelianGeometry.Foundations.Curves.DivisorNormalForm.BasePoints
import AnabelianGeometry.Foundations.Curves.DifferentialForms.SimplePole
import AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.Main
import AnabelianGeometry.Foundations.Curves.DivisorFiniteness.EffectiveDivisorsAndClasses
import AnabelianGeometry.Foundations.Statements.UnitRootCharacters.GeometricCurve
import AnabelianGeometry.Foundations.Curves.FunctionFieldPlaces.PrincipalDegreeZero
import AnabelianGeometry.Foundations.FundamentalGroups.Descent.FiniteData
import AnabelianGeometry.Foundations.Assembly.FiniteClasses.AbstractFrame
import AnabelianGeometry.Foundations.FieldTheory.Ultraproduct.Defs
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.Statement
import AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOne.Representations
import AnabelianGeometry.Foundations.Families.CurveModels.AbstractModel
import AnabelianGeometry.Foundations.Curves.PoleOrders.PoleDivisorDegree
import AnabelianGeometry.Foundations.Curves.FunctionFields.SinglePoleFunction
import AnabelianGeometry.Foundations.FundamentalGroups.TowerKummerTheory.PicardTorsionCount
import AnabelianGeometry.Foundations.Adeles.NonabelianHondaTate.GroupData
import AnabelianGeometry.Foundations.Curves.ConstantExtension.PlaceExtension
import AnabelianGeometry.Foundations.Curves.ConstantExtension.LinearDisjointness
import AnabelianGeometry.Foundations.Curves.ConstantExtension.RiemannRochDimension
import AnabelianGeometry.Foundations.Curves.UltraproductRiemannRoch.ValuationLemmas
import AnabelianGeometry.Foundations.Curves.FunctionDegree.PoleDivisorDegree
import AnabelianGeometry.Foundations.LFunctions.CharacterSumVanishing.RiemannRoch
import AnabelianGeometry.Foundations.Curves.ConstantExtension.ResidueEmbedding
import AnabelianGeometry.Foundations.Curves.ConstantExtension.RiemannRochVanishing
import AnabelianGeometry.Foundations.Curves.FunctionDegree.DivisorDegree
import AnabelianGeometry.Foundations.Curves.UltraproductGenus.DivisorSums
import AnabelianGeometry.Foundations.Curves.UltraproductGenus.PlaceDegree
import AnabelianGeometry.Foundations.Curves.UltraproductGenus.RiemannRochHypotheses
import AnabelianGeometry.Foundations.Curves.Specialization.SecondGeneratorDegree
import AnabelianGeometry.Foundations.FundamentalGroups.ProSigmaLevels.IntermediateConstants
import AnabelianGeometry.Foundations.Valuations.TowerPlaces.ValuationExtension
import AnabelianGeometry.Foundations.TraceFormula.CurveTraceFormula.FiniteZeros
import AnabelianGeometry.Foundations.Families.DefinableFunctions.RiemannRochSpaces
import AnabelianGeometry.Foundations.ClassFieldTheory.WeilReciprocity.PowerResidues
import AnabelianGeometry.Foundations.Curves.PlacesAndDivisors.SameDivisor

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace RiemannRochFunctionOrders

open FunctionFieldLFunctionRoots

variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L]

theorem riemannRoch_finrank_eq_of_le_deg (hL : B.IsFunField k L) (g : ℕ) (hg : B.IsGenus k L g) (E : B.HDiv k L) (hE : 2 * (g : ℤ) - 1 ≤ B.HDiv.deg E) :
    (Module.finrank k (B.LSp E) : ℤ) = B.HDiv.deg E + 1 - g := by
  obtain ⟨K, hK⟩ := PadicSections.K.riemann_roch_any_char k L hL g hg
  have e0 := hK 0
  have e1 := hK K
  rw [sub_zero] at e0
  rw [sub_self] at e1
  rw [V.CPMove_deg_zero] at e0
  have hdK : B.HDiv.deg K = 2 * (g : ℤ) - 2 := by linarith
  have hz : B.LSp (K - E) = ⊥ := by
    apply riemannRochSpace_eq_bot_of_deg_neg hL
    rw [V.CPMove_deg_sub]; omega
  have := hK E
  rw [hz, finrank_bot] at this
  simpa using this

end RiemannRochFunctionOrders
end G
end PadicSections
