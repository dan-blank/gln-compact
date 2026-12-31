import AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.ArithmeticForms.EmbeddingData

open scoped BigOperators

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.ArithmeticForms₂

open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Polynomial

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]
  [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] {K : Type} [NontriviallyNormedField K]
  [IsUltrametricDist K] {iK : K →+* ℂ_[p]} {d : ℕ}

variable (B : ho_Dat p CC K iK d) [CharZero K]

instance instCharZeroGaussCompletion : CharZero (GaussCompletion K d) :=
  (RingHom.charZero_iff (gaussCompletionConst K d).injective).mp inferInstance

variable (HH : Type) [Field HH] [Algebra (GaussCompletion K d) HH] [FiniteDimensional (GaussCompletion K d) HH]

end AbsoluteGrothendieck.GaussFieldAbelConverse.ArithmeticForms₂

end
