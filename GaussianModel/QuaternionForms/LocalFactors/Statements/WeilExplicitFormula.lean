import GaussianModel.QuaternionForms.LocalFactors.Statements.LocalTheorems
import GaussianModel.QuaternionForms.Complements.Places.ExplicitFormula

noncomputable section
namespace QuaternionForms.Stated
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory Cone Translations
open GaussianFoundations (Flow)
open GaussianFoundations.Statement (factorAt)
open GaussianFoundations.Zeros (URep Spectrum Irr tilde)
variable {K L G X : Type} [CField K] [CField L] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] {α : Translations K Flow.line}
  {β : Translations L (Flow.line × G)} {i : K →ₒ L} {Z : Flow} {κ : Measure Z} [MeasurableSpace X] {μ : Measure X} {F : X → ℂ} {φ : ℝ → ℝ}

instance instBorelSpaceUnitsQuaternionReal : BorelSpace (Quaternion ℝ)ˣ := ⟨borel_comap.symm.trans (congrArg _ Units.isEmbedding_val₀.eq_induced.symm)⟩

variable [α.Integral]

end QuaternionForms.Stated
