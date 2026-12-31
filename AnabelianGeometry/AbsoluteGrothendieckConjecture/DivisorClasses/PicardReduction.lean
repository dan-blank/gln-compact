import AnabelianGeometry.AbsoluteGrothendieckConjecture.DivisorClasses.PicardStatements
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.MarkingStatement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ThricePuncturedLine.Statement02
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceGluing.Defs

namespace AbsoluteGrothendieck.CurvePicardCorrespondences
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord formOrder₂ deg Dv IsRiemannGenus WW dm)
open AbsoluteGrothendieck.ClassGroupPTorsion (Fb)
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂ Eps)
open AbsoluteGrothendieck.GenusZeroProLGluing (IsEmbeddingOverBase)
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section

section Cov
variable {k : Type} [Field k]
def Deck {X Y : Cv k} (i : X.F →ₐ[k] Y.F) (y : Y.F) (ζ : k) (σ : RingAut Y.F) : Prop :=
  (∀ f : X.F, σ (i f) = i f) ∧ σ y = algebraMap k Y.F ζ * y
variable {G : Type} [Group G] [Fintype G]
variable [CharZero k]
end Cov

end
end AbsoluteGrothendieck.CurvePicardCorrespondences
