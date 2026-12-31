import GaussianModel.MaassForms.RichFields.UltraproductSubfields
import GaussianModel.Foundations.Statement.Nullstellensatz.Constants
import GaussianModel.Foundations.Galois.Defs

noncomputable section
namespace Maass.Remote
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz Filter Topology MeasureTheory
variable {K F E : Lin} [Tensor K] [Tensor F] [Tensor E]

structure Over (K : Lin) [Tensor K] where
  Ω : Lin
  [tensor : Tensor Ω]
  [complete : Complete Ω]
  [rich : IsRich Ω]
  j : SitedFieldEmbedding K Ω

attribute [instance] Over.tensor Over.complete Over.rich

structure IsInvariant (f : SitedFieldEmbedding K F) (d : ∀ {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω], SitedFieldEmbedding F Ω → SitedFieldEmbedding F Ω → ℝ) : Prop where
  euclidean : ∃ n : ℕ, ∀ M : Over K, ∃ p : SitedFieldEmbedding F M.Ω → EuclideanSpace ℝ (Fin n),
    ∀ τ, τ.comp f = M.j → ‖p τ‖ ≤ 1 ∧ ∀ τ', τ'.comp f = M.j → d τ τ' = dist (p τ) (p τ')
  comp {Ω Ω' : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] [Tensor Ω'] [Complete Ω'] [IsRich Ω'] (σ : SitedFieldEmbedding Ω Ω') {τ τ' : SitedFieldEmbedding F Ω} :
    τ.comp f = τ'.comp f → d (σ.comp τ) (σ.comp τ') = d τ τ'
  tendsto {I : Type} (𝒰 : Ultrafilter I) {Ω : I → Lin} [∀ i, Tensor (Ω i)] [∀ i, Complete (Ω i)] [∀ i, IsRich (Ω i)] {τ τ' : ∀ i, SitedFieldEmbedding F (Ω i)} :
    (∀ i, (τ i).comp f = (τ' i).comp f) → Tendsto (fun i => d (τ i) (τ' i)) 𝒰 (𝓝 (d (.ulim 𝒰 τ) (.ulim 𝒰 τ')))

end Maass.Remote
