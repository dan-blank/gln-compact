import AnabelianGeometry.Foundations.Statements.PurityGLn.PlacesAndPoints
noncomputable section
open Classical
namespace PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands FunctionFieldLanglands.LocalSystemEquidistribution
def P1 : Prop := ∀ (ka kb : Type) [Field ka] [Field kb] [Algebra ka kb] (l : ℕ) [Fact l.Prime] (A : Type) [CommRing A] [IsDomain A] [Algebra ka A] (a : A) (R : LadicGaloisSystem l A), Base ka kb l → Nice ka A a → Algebra.trdeg ka A ≤ 1 → R.Simple → R.HasFiniteDeterminant → R.Unr kb ka a → R.IsNormalizedPureSystem ka kb a
def P2 : Prop := ∀ (ka kb : Type) [Field ka] [Field kb] [Algebra ka kb] (l : ℕ) [Fact l.Prime] (A : Type) [CommRing A] [IsDomain A] [Algebra ka A] (a : A) (R : LadicGaloisSystem l A), Base ka kb l → Nice ka A a → R.Simple → R.HasFiniteDeterminant → R.Unr kb ka a → ∃ a', a ∣ a' ∧ a' ≠ 0 ∧ R.IsNormalizedPureSystem ka kb a'
end PadicSections.G.PurityGeneralLinear
