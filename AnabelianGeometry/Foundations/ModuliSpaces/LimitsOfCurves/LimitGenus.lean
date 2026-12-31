import AnabelianGeometry.Foundations.ModuliSpaces.LabelledCurves.RigidRange
import AnabelianGeometry.Foundations.Families.CurveModels.LimitOrder
import AnabelianGeometry.Foundations.Families.DefinableFunctions.RiemannRochSpaces
import AnabelianGeometry.Foundations.Assembly.Ultraproduct.LimitFunctionField
import AnabelianGeometry.Foundations.Families.MarkedCurves.TwistedConstants
import AnabelianGeometry.Foundations.Curves.PicardTorsion.ReductionToSpecialization

noncomputable section

namespace PadicSections
namespace G
namespace ModCC7A

open B B.UnivA B.UnivB B.UnivC UltralimitFunctionField FrattiniFrame FamilyLimitIsomorphism

variable {F : Fam} {U : Ultrafilter ℕ} {ix : ℕ → F.I}

theorem alg_mk (c : ∀ i, F.k) : algebraMap (UP U (kS F)) (UP U (GeneralFunctionFieldSequence F ix)) (UltralimitFunctionField.mk U c) =
    UltralimitFunctionField.mk U (fun i => algebraMap F.k (F.L (ix i)) (c i)) := rfl

end ModCC7A
end G
end PadicSections
