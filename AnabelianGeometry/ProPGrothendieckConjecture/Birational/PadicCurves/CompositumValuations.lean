import AnabelianGeometry.ProPGrothendieckConjecture.Birational.CurveOverAlgebraicNumbers
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.GenericPoint
import AnabelianGeometry.ProPGrothendieckConjecture.Birational.AlgebraicCurves.EmbeddingOpenMap
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.PuncturedCurves.TripodFreeFactor.TripodPlaces
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Assembly.Part01
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.MapSubspace
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.ConstantExtension.FieldExtension
import AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Curves.ConstantExtension
import AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.ConstantExtension.Part06
import AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.ConstantExtension.Part07

noncomputable section
namespace ProPGrothendieck.Birational₂
open IntermediateField
set_option linter.unusedSectionVars false
variable {K0 K W Ω : Type} [Field K0] [CharZero K0] [Field K] [CharZero K] [Field W] [IsAlgClosed W] [Field Ω] [IsAlgClosed Ω] [Algebra K0 W] [Algebra K Ω]
variable (K) in
def dsK (J : W →+* Ω) (x : Ω) : Prop := ∀ s : Ω ≃ₐ[K] Ω, (∀ y, IsAlgebraic K y → s y = y) → (∀ z, s (J z) = J z) → s x = x
structure dsH (φ : K0 →+* K) (J : W →+* Ω) (t : W) : Prop where
  c : ∀ c, J (algebraMap K0 W c) = algebraMap K Ω (φ c)
  n : Transcendental K (J t)
  a : Algebra.IsAlgebraic K0⟮t⟯ W
  b : Algebra.IsAlgebraic K⟮J t⟯ Ω
  h : ∀ z c, IsAlgebraic K0 z → J z = algebraMap K Ω c → z ∈ Set.range (algebraMap K0 W)
  s : ∀ s : Ω ≃ₐ[K] Ω, (∀ z, IsAlgebraic K0 z → s (J z) = J z) → ∀ y, IsAlgebraic K y → s y = y
variable {φ : K0 →+* K} {J : W →+* Ω} {t : W} (H : dsH φ J t)
include H
variable {F : IntermediateField K Ω} {E : IntermediateField K0 W} (m : ∀ z, z ∈ E ↔ J z ∈ F) (u : J t ∈ F)
include m u
variable (k : ∀ x ∈ F, dsK K J x)
include k
end ProPGrothendieck.Birational₂
