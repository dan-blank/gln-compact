import Mathlib
import AnabelianGeometry.Foundations.WildCovers.Frame.Defs
import AnabelianGeometry.Foundations.FunctionFields.KummerCover.AlgebraicClosureStatements

noncomputable section

namespace PadicSections
namespace H

open PadicSections.B

structure KummerCoverData where
  k : Type
  [fk : Field k]
  [nk : NumberField k]
  FZk : Type
  [fZk : Field FZk]
  FYk : Type
  [fYk : Field FYk]
  FY : Type
  [fY : Field FY]
  [aZk : Algebra k FZk]
  [aZY : Algebra FZk FYk]
  [aYk : Algebra k FYk]
  [aY : Algebra (AlgebraicClosure k) FY]
  [aYY : Algebra FYk FY]
  act : AbsGaloisGroup k → ConstantPreservingAut₃ (AlgebraicClosure k) FY
  δ : ConstantPreservingAut₃ (AlgebraicClosure k) FY
  fk0 : FZk
  yk : FYk
  xs : ℕ → HPlace k FZk
  pts : ℕ → HPlace k FYk

attribute [instance] KummerCoverData.fk KummerCoverData.nk KummerCoverData.fZk KummerCoverData.fYk KummerCoverData.fY KummerCoverData.aZk KummerCoverData.aZY KummerCoverData.aYk KummerCoverData.aY KummerCoverData.aYY


end H
end PadicSections
