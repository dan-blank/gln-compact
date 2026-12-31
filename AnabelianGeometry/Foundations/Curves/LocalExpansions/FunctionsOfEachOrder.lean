import AnabelianGeometry.Foundations.Curves.GenericPoint.RiemannRochSpaces
import AnabelianGeometry.Foundations.Curves.DivisorNormalForm.BasePoints
import AnabelianGeometry.Foundations.Curves.DifferentialForms.SimplePole
import AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.Main
import AnabelianGeometry.Foundations.Curves.DivisorFiniteness.EffectiveDivisorsAndClasses
import AnabelianGeometry.Foundations.Statements.UnitRootCharacters.ShiftedDegreeIdentity
import AnabelianGeometry.Foundations.Curves.FunctionFieldPlaces.Main
import AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOneTower.TraceFormulaWeight
import AnabelianGeometry.Foundations.Families.CurveModels.AbstractModel
import AnabelianGeometry.Foundations.Families.FrobeniusRankSpecialisation.MatrixRankBaseChange
import AnabelianGeometry.Foundations.Curves.FrobeniusStableRank.Statements
import AnabelianGeometry.Foundations.Curves.PoleOrders.PoleDivisorDegree
import AnabelianGeometry.Foundations.Families.CurveModels.PrincipalDivisorFamilies
import AnabelianGeometry.Foundations.Curves.FunctionFields.SinglePoleFunction
import AnabelianGeometry.Foundations.FundamentalGroups.TowerKummerTheory.PicardTorsionCount
import AnabelianGeometry.Foundations.Adeles.NonabelianHondaTate.ZetaPurityStatements
import AnabelianGeometry.Foundations.Curves.PicardTorsion.AllClosedFields
import AnabelianGeometry.Foundations.Curves.PicardTorsion.CountableClosedFields
import AnabelianGeometry.Foundations.Valuations.ConstantExtensionPlaces.ResidueFieldEmbeddings
import AnabelianGeometry.Foundations.FundamentalGroups.ProSigmaLevels.IntermediateConstants
import AnabelianGeometry.Foundations.Valuations.TowerPlaces.ValuationExtension
import AnabelianGeometry.Foundations.TraceFormula.CurveTraceFormula.FiniteZeros
import AnabelianGeometry.Foundations.Families.DefinableFunctions.RiemannRochSpaces
import AnabelianGeometry.Foundations.AutomorphicForms.AdditiveCharacterCongruences.RiemannRochLargeDegree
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
