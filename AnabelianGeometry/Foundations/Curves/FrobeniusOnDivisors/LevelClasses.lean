import AnabelianGeometry.Foundations.Curves.WeilDifferentials.ValueMultiplicative
import AnabelianGeometry.Foundations.Curves.BaseChange.Part01
import AnabelianGeometry.Foundations.Curves.DivisorFiniteness.EffectiveDivisorsAndClasses
import AnabelianGeometry.Foundations.Curves.FrobeniusOnDivisors.PreservesPrincipal
import AnabelianGeometry.Foundations.Statements.MarkedCurves.AllGenera
import AnabelianGeometry.Foundations.RepresentationTheory.ElementarySubgroups.Main
import AnabelianGeometry.Foundations.RepresentationTheory.BrauerInduction.Descent
import AnabelianGeometry.Foundations.RepresentationTheory.BrauerInduction.Lattice
import AnabelianGeometry.Foundations.RepresentationTheory.InducedCharacters.Main
import AnabelianGeometry.Foundations.RepresentationTheory.CliffordTheory.MatrixRepresentation
import AnabelianGeometry.Foundations.Statements.MarkedCurves.FamilyCalculus
import AnabelianGeometry.Foundations.Families.UltraproductLimits.Isomorphism
import AnabelianGeometry.Foundations.Families.UltraproductLimits.GeneralIsomorphism
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroMaximalIdeal.Statement
import AnabelianGeometry.Foundations.LFunctions.OrbitEulerProducts.Statement
import AnabelianGeometry.Foundations.Families.DefinableFunctions.ClosureProperties
import AnabelianGeometry.Foundations.Curves.PicardTorsion.DegreeInvariance

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

theorem dvF_mul {κ F : Type} [Field κ] [IsAlgClosed κ] [Field F] [Algebra κ F] (hF : B.IsFunField κ F)
    {f g : F} (hf : f ≠ 0) (hg : g ≠ 0) : dvF κ (f * g) = dvF κ f + dvF κ g := by
  refine dvF_eq hF (mul_ne_zero hf hg) fun V t ht => ?_
  rw [map_mul, RiemannRochSpaceMembership.isDivOf_functionDivisor hF hf V t ht, RiemannRochSpaceMembership.isDivOf_functionDivisor hF hg V t ht, Finsupp.add_apply,
    zpow_add₀ (B.Voc_unif_ne_zero V ht)]

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
