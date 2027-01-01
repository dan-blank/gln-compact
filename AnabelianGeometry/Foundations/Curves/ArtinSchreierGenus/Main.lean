import Mathlib
import AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.TowerPairs
import AnabelianGeometry.Foundations.Curves.GenericPoint.FiniteExtension
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import AnabelianGeometry.Foundations.Valuations.FundamentalIdentity.Main
import AnabelianGeometry.Foundations.Curves.CyclicCovers.KummerLocalStatements
import AnabelianGeometry.Foundations.Curves.CyclicCovers.KummerRamificationStatements
import AnabelianGeometry.Foundations.Curves.KummerCoverFibres.Divisors
import AnabelianGeometry.Foundations.Curves.CyclicCovers.KummerRamification
import AnabelianGeometry.Foundations.Curves.CyclicCovers.KummerUnramified
import AnabelianGeometry.Foundations.Curves.CyclicCovers.KummerDegree
import AnabelianGeometry.Foundations.FunctionFields.KummerCover.HurwitzGenus
import AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PrincipalDegreeZero
import AnabelianGeometry.Foundations.Curves.CartierOperator.LocalDifferentials
import AnabelianGeometry.Foundations.Curves.CartierOperator.KernelAndOrders
import AnabelianGeometry.Foundations.Curves.CartierInjectivity.CoefficientOrder
import AnabelianGeometry.Foundations.WildCovers.Chart.UnitConditionGeometric
import AnabelianGeometry.Foundations.WildCovers.FunctionFields.PlacesAndForms
import AnabelianGeometry.Foundations.FunctionFields.KummerCover.UniformizerValue
import AnabelianGeometry.Foundations.Curves.SClassGroup.PrincipalDivisorDegree
import AnabelianGeometry.Foundations.Statements.DigitWordLemma.Defs
import AnabelianGeometry.Foundations.Statements.MarkedCurves.AllGenera
import AnabelianGeometry.Foundations.FundamentalGroups.VirtualCurves.TowerArbitraryGenus
noncomputable section
open Classical
namespace PadicSections.G.RegularFunctionConstant
open PadicSections.B

theorem const_of_reg {k F : Type} [Field k] [Field F] [Algebra k F]
    (h1 : Module.finrank k (LSp (0 : HDiv k F)) = 1) (a : F) (ha : ∀ Q : HPlace k F, a ∈ Q.1) :
    ∃ c : k, algebraMap k F c = a := by
  have hreg : ∀ b : F, (∀ Q : HPlace k F, b ∈ Q.1) → b ∈ LSp (0 : HDiv k F) := fun b hb =>
    Submodule.subset_span (fun Q s _ => by
      rw [Finsupp.zero_apply, neg_zero, zpow_zero]
      exact (ValuationSubring.valuation_le_one_iff _ _).2 (hb Q))
  let o : LSp (0 : HDiv k F) := ⟨1, hreg 1 (fun Q => Q.1.one_mem)⟩
  have ho : o ≠ 0 := fun h => one_ne_zero (congrArg Subtype.val h)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' o ho).1 h1 ⟨a, hreg a ha⟩
  refine ⟨c, ?_⟩
  have := congrArg Subtype.val hc
  simpa [o, Algebra.smul_def] using this

end PadicSections.G.RegularFunctionConstant
