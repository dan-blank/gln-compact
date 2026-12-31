import GaussianModel.QuaternionForms.Zeros.Series.Model
import GaussianModel.QuaternionForms.Zeros.Limit.Theorems
import GaussianModel.QuaternionForms.Length.Theorems

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory Products SeriesFamily
open scoped ENNReal NNReal

variable {E R ι κ α : Type} [VField E] [NRing R] [Fintype ι] [Countable κ]

instance SeriesFamily.hasConst_int : HasConst (𝒪 E) := ⟨_, _, _, VField.serves E⟩

variable [VComplete E] (F : SeriesFamily (𝒪 E) ι κ) {s : ι → ℝ≥0} {Λ : ι → Set (Scalar E)}

end QuaternionForms
