import GaussianModel.MaassForms.TwoLegs.Boxes.Defs
import GaussianModel.SteinbergRankThree.Shimura.WeilGroup.ArtinMap

noncomputable section
namespace SteinbergRankThree.Line
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Maass.Legs Filter
open scoped Classical

class Boxes : Prop where
  isBox {τ : Scale} {F : Type} [Field F] [NumberField F] {L : Lin} [World L] (𝓦 : Wide τ F L) (u : Dial L)
    (P : Legs.Pattern L (NumberField.mixedEmbedding.mixedSpace F)) {z} :
    (∀ y, On u.sitesᶜ (P y)) → P.mark z = ⊤ → IsBox (fun 𝔭 => 𝓦.div (some 𝔭)) (P.box 𝓦.toMatrices u z)
  near {τ : Scale} {F : Type} [Field F] [NumberField F] {L : Lin} [World L] (𝓦 : Wide τ F L) (u : Dial L)
    (P : Legs.Pattern L (NumberField.mixedEmbedding.mixedSpace F)) :
    (∀ y, On u.sitesᶜ (P y)) → ∀ ε > 0, ∃ δ > 0, ∀ᶠ c in fine F, ∀ z z', P.mark z = ⊤ → P.mark z' = ⊤ → z' - z ∈ Ideles.small F 1 δ → ∀ s > 0,
      dist (P.box 𝓦.toMatrices u z c s) (P.box 𝓦.toMatrices u z' c s) ≤ ε

class Scales : Prop where
  out {τ : Scale} {F : Type} [Field F] [NumberField F] {L : Lin} [World L] (𝓦 : Wide τ F L) (X : Marked F L) {s : ℝ} (D) :
    0 < s → count 𝓦.toMatrices X s (s * D) = s * count 𝓦.toMatrices X 1 D

end SteinbergRankThree.Line
