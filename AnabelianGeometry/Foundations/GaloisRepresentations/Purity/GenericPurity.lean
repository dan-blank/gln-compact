import AnabelianGeometry.Foundations.Statements.PurityGLn.PlacesAndPoints
import AnabelianGeometry.Foundations.GaloisRepresentations.Weights.Fibrations
noncomputable section
open Classical Matrix Filter Topology
namespace PadicSections.G.FunctionFieldLanglands.GenericPurity
open LocalSystemEquidistribution SpecializationOpenStabilizer FibrationGenerators PushforwardCyclotomicCharacter
variable {ka kb : Type} [Field ka] [Field kb] [Algebra ka kb] {l : ℕ} [Fact l.Prime] {A B : Type} [CommRing A] [IsDomain A] [Algebra ka A] [CommRing B] [IsDomain B] [Algebra ka B]
variable (ka kb l A) in
def SimpleSystemsGenericallyPure : Prop := ∀ a : A, Nice ka A a → ∀ X : LadicGaloisSystem l A, X.Simple → X.Unr kb ka a → ∃ a', a' ≠ 0 ∧ a ∣ a' ∧ ∀ io, ∃ s, 0 < s ∧ IsPureOfModulus ka kb X a' io s
variable [Algebra A B] [IsScalarTower ka A B] {b : B} {e : FractionFieldClosure A →+* FractionFieldClosure B} {r : FractionFieldGaloisGroup B →* FractionFieldGaloisGroup A} {X : LadicGaloisSystem l B}
  (hP : Pts) (h1 : PushforwardRelDimOne) (hk' : WeightZeroRankOne) (hF : PushforwardHypotheses ka kb b (LocalSystemEquidistribution.one l B) e) (h : IsGaloisRestrictionAlong kb (IsScalarTower.toAlgHom ka A B) r) (hr : ∀ g x, g (e x) = e (r g x)) (hS : X.Unr kb ka b) (hA : SimpleSystemsGenericallyPure ka kb l A)
include hP h1 hk' hF h hr hS hA
end PadicSections.G.FunctionFieldLanglands.GenericPurity
