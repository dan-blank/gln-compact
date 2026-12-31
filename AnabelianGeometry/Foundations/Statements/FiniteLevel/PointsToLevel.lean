import AnabelianGeometry.Foundations.Families.FrobeniusCounts.PrimeDivisibility
import AnabelianGeometry.Foundations.Statements.PurityGLn.PlacesAndPoints
noncomputable section
open Classical
namespace PadicSections.G.FiniteLevelTraceSums.PointsToLevelStatements
open Function PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution PadicSections.G.FrobeniusCount
def ForAllAffineCharts (P : ∀ (ka kb : Type) [Field ka] [Field kb] [Algebra ka kb] (l : ℕ) [Fact l.Prime] (A : Type) [CommRing A] [IsDomain A] [Algebra ka A], A → ℕ → (PadicAlgCl l →+* ℂ) → Prop) : Prop :=
  ∀ (ka kb : Type) [Field ka] [Field kb] [Algebra ka kb] (l : ℕ) [Fact l.Prime] (A : Type) [CommRing A] [IsDomain A] [Algebra ka A] (a : A) (d : ℕ) io,
    Base ka kb l → Nice ka A a → Algebra.trdeg ka A = d → P ka kb l A a d io
def HomSystemPurityStatement : Prop := ForAllAffineCharts fun ka kb _ _ _ l _ A _ _ _ a _ io => ∀ P R R' : FunctionFieldLanglands.LocalSystemEquidistribution.LadicGaloisSystem l A, P.Hom R R' → R.IsNormalizedPureSystem ka kb a → R'.IsNormalizedPureSystem ka kb a → P.Unr kb ka a ∧ P.Pure kb ka a io 0 ∧
  ∀ n, 1 ≤ n → ∀ z ∈ RationalPointsOfBasicOpen ka kb a n, ‖io (R.tr n z)‖ ≤ R.d ∧ io (P.tr n z) = io (R.tr n z) * star (io (R'.tr n z))
end PadicSections.G.FiniteLevelTraceSums.PointsToLevelStatements
