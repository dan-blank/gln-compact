import Mathlib
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.MovingLemma
import AnabelianGeometry.Foundations.Curves.KummerPlaces.ConstantResidues
import AnabelianGeometry.Foundations.Valuations.FundamentalIdentity.PlaceBelow
import AnabelianGeometry.Foundations.Curves.Curves.WeilDifferentials.Defs
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup
import AnabelianGeometry.Foundations.Assembly.Reconstruction.Main
import AnabelianGeometry.Foundations.FunctionFields.DivisorNorm.DiscreteValuationRing
import AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PoleDegree
import AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.AlgebraicallyClosed
import AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PrincipalDegreeZero
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.FieldTransport.Places

noncomputable section

namespace PadicSections
namespace G
namespace PlacePullbackByAutomorphism

open B

variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem const_of (hL0 : Module.finrank k (LSp (0 : HDiv k L)) = 1) (h : L)
    (hh : ∀ V : HPlace k L, V.1.valuation h ≤ 1) : ∃ c : k, h = algebraMap k L c := by
  have hin : ∀ x : L, (∀ V : HPlace k L, V.1.valuation x ≤ 1) → x ∈ LSp (0 : HDiv k L) := by
    intro x hx
    refine Submodule.subset_span ?_
    intro V t _
    simpa using hx V
  have h1 : (1 : L) ∈ LSp (0 : HDiv k L) := hin 1 fun V => by simp
  have hne : (⟨1, h1⟩ : LSp (0 : HDiv k L)) ≠ 0 := fun e => one_ne_zero (congrArg Subtype.val e)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hne).1 hL0 ⟨h, hin h hh⟩
  refine ⟨c, ?_⟩
  have := congrArg Subtype.val hc
  simp only [SetLike.val_smul] at this
  rw [← this, Algebra.algebraMap_eq_smul_one]

end PlacePullbackByAutomorphism
end G
end PadicSections
