import GaussianModel.RankTwo.Foundations.ValuedFields.Defs
import GaussianModel.Foundations.Laurent.OperatorCorrespondence.Basic
import GaussianModel.RankTwo.Foundations.SampledSystems.Defs
import GaussianModel.RankTwo.Foundations.ValuedFields.Commensurability
import GaussianModel.RankTwo.Foundations.SampledSystems.Values
import GaussianModel.RankTwo.Foundations.Weights.Cells
import GaussianModel.MaassForms.Adelic.Matrix
import GaussianModel.RankTwo.Lattices.RayClasses
import GaussianModel.RankTwo.Foundations.ValuedFields.Fibre
import GaussianModel.RankTwo.Foundations.ValuedFields.Support
import GaussianModel.MaassForms.Reduction.Valuation.ResidueField
import GaussianModel.MaassForms.Reduction.ValuationRanks.PoleRanks
import GaussianModel.MaassForms.Variety.Classes
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import GaussianModel.MaassForms.Variety.Degree.SystemHeight
import GaussianModel.MaassForms.Variety.Hull.Map
import GaussianModel.RankTwo.BaseChange.ClassCalculus.TiltedHeights
import GaussianModel.MaassForms.Variety.Cut.Subspaces
import GaussianModel.MaassForms.Variety.StableHull.CorankInOneField
import GaussianModel.MaassForms.Variety.Hull.Family
import GaussianModel.MaassForms.Variety.Cut.Rulings
import GaussianModel.MaassForms.Variety.IntersectionForm.ClassPolynomials
import GaussianModel.MaassForms.Variety.Volume.Main
import GaussianModel.MaassForms.Variety.Divisor.Petridis
import GaussianModel.MaassForms.Variety.IntersectionForm.Cycle
import GaussianModel.MaassForms.Variety.IntersectionForm.SharpSubvarieties
import Mathlib.Analysis.InnerProductSpace.Basic
import GaussianModel.RankTwo.BaseChange.Slopes.FrameExtension
import GaussianModel.RankTwo.BaseChange.Slopes.SlopeAdditivity
import GaussianModel.RankTwo.BaseChange.Slopes.FramesOfHeight
import GaussianModel.RankTwo.BaseChange.Slopes.Boxes
import GaussianModel.RankTwo.Foundations.SampledSystems.Embedding
import GaussianModel.RankTwo.Foundations.Weights.RieszExtension
import GaussianModel.MaassForms.Subsystems.Compactness.Subsystems
import GaussianModel.MaassForms.Classes.HallLemma
import GaussianModel.MaassForms.RichFields.UltraproductRepresentatives
import GaussianModel.MaassForms.RichFields.CompositumEmbedding
import GaussianModel.RankTwo.Foundations.LatticeBases.ReducedTests
import GaussianModel.MaassForms.RichFields.UltralimitMaps

noncomputable section
namespace RankTwoForms.Same.Twist
open GaussianFoundations GaussianFoundations.Galois Maass Points Heights Heights.Complete Filter
variable {Ω K : Lin} [Tensor Ω] [GaussianFoundations.Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} (Q : Sample S f)
  {𝓢 : Component.Surface K Q.P} (𝓕 : Frames 𝓢)

variable (𝓢) in
def Computes (s : Leg) (d : Fin 2 → ℝ) (Z : Sys (Fun K)) (Λ ε : ℝ) (X : Frame K Q.P) : Prop := ∀ v ∈ ({𝓢.w, 𝓢.g} : Set _), ∀ Y, (Q.leg s).IsLattice v Z Y →
  |(X.toSample₂ * Y).hull v (Λ * (s * X.κ)) / (s * X.κ * (X.rank * Z.rank)) - (S.surf.map (legEmb S f s)).V.hull Z d Λ| ≤ ε

def Scales : Prop := ∀ ⦃s : Leg⦄ ⦃a b ε : ℝ⦄ (t : Finset (Sys (Fun K) × ℝ)), (0 : ℝ) < s → 0 < a → 0 < b → 0 < ε → (∀ p ∈ t, (S.surf.map (legEmb S f s)).Fixed p.1 ∧ 0 ≤ p.2) →
  ∃ᶠ y in tamePairs 𝓕 a b, ∀ p ∈ t, Computes Q 𝓢 s ![b, a / s] p.1 p.2 ε y.1 ∧ Computes Q 𝓢 s ![b, a / s] p.1 p.2 ε (y.1.toSpace • y.2)

end RankTwoForms.Same.Twist
