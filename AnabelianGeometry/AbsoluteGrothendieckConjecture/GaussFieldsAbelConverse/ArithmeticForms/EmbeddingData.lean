import AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.ArithmeticForms.GeneratorChange
import AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.Statement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussCompletionMoments.CompletedField
import AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.LogDerivative.ClosedSubfields

open scoped BigOperators

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.ArithmeticForms₂

open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Polynomial

structure ho_Dat (p : ℕ) [Fact p.Prime] (CC : Type) [NontriviallyNormedField CC] (K : Type)
    [NontriviallyNormedField K] [IsUltrametricDist K] (iK : K →+* ℂ_[p]) (d : ℕ) where
  S0 : gaussFieldSetting p CC
  hx0 : S0.x ∈ S0.FF0
  io : ℂ_[p] →+* CC
  io_norm : ∀ z, ‖io z‖ = ‖z‖
  gaussEmbeddingRange : ∀ c, c ∈ S0.C' ↔ ∃ z, io z = c
  hg : S0.g = d + 1
  ι : GaussCompletion K d →+* CC
  ι_norm : ∀ f, ‖ι f‖ = ‖f‖
  ι_κ : ∀ c, ι (gaussCompletionConst K d c) = io (iK c)
  ι_θ : ∀ a, ι (gaussCompletionVar K d a) = S0.y (Fin.cast hg.symm a)

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]
  [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] {K : Type} [NontriviallyNormedField K]
  [IsUltrametricDist K] {iK : K →+* ℂ_[p]} {d : ℕ}

variable (B : ho_Dat p CC K iK d)

end AbsoluteGrothendieck.GaussFieldAbelConverse.ArithmeticForms₂

end
