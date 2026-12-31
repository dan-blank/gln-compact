import GaussianModel.FormsAsCovers.Cover.Model.SectionAlgebra.Scalars
import GaussianModel.FormsAsCovers.Cover.Model.AutomorphismAction
import GaussianModel.FormsAsCovers.FibrePowers.TotalSpace.Maps

namespace FormsAsCovers.Cover.Model
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Filter Topology FormsAsCovers.Powers
open Grand.Volume (Exact vol single)
open Grand.Variety (late ev od emb Consts)
open scoped Pointwise Grand.Volume
noncomputable section
variable {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] {k : SubField Ω} [Exact k] {J E E' : Type} [Fintype J] [DecidableEq J] {𝓕 : J → Factor} {φ : Powers.Flow k}
  {𝓚 : Compositum 𝓕 φ} {R : ∀ j, (𝓕 j).Ruler} (𝓢 : 𝓚.smallness.Stable late (𝓚.ruler R)) [AddCommGroup E] [AddCommGroup E'] (f : E →+ ∀ j, (𝓕 j).E) {d : ℕ} {δ : ℝ}

local notation "K" => Op k.lin

variable (𝓚) in
def Thin (δ : ℝ) (t : Set (E × Op Ω)) : Prop := t.Finite ∧ ∀ᶠ n in late, 𝓚.smallness.TinySet δ ((fun p => ev (𝓚.units f p.1 n) * od p.2) '' t)

variable [Module ℚ E] (e : 𝓢.D = d) (𝒮 : Scalars (Op Ω) E (Op k.lin))

structure Chart (V : Submodule ℚ E) where
  X : Variety K V d
  numbers : X.numbers = (𝓚.numbers 𝓢 e).comap (f.comp V.subtype.toAddMonoidHom)
  [consts : Consts (Op Ω) X.F]
  hom : 𝒮.G →ₒ X.F
  onto : Function.Surjective hom
  unit (ψ : V) : hom (𝒮.x ψ) = X.x ψ
  old (s) : hom (emb (Op Ω) _ s) = emb _ _ s
  const (a) : hom (emb K _ a) = emb _ _ a
  shaped (m : ℕ) : ∀ᶠ i in late, Shaped X.x (Thin 𝓚 (f.comp V.subtype.toAddMonoidHom) (1 / (m + 1))) (X.base i)

attribute [instance] Chart.consts

structure Twist (σ : SitedFieldEmbedding Ω Ω) (g : E →+ E) (γ : 𝒮.G →ₒ 𝒮.G) : Prop where
  small : Tendsto (image σ) 𝓢.counter.small 𝓢.counter.small
  mono {ψ a} : (𝓚.monos 𝓢).Mono (f ψ) a → (𝓚.monos 𝓢).Mono (f (g ψ)) (OpHom.ofFEmb σ ∘ a)
  const (a) : γ (emb K _ a) = emb _ _ a
  old (a) : γ (emb (Op Ω) _ a) = emb _ _ (OpHom.ofFEmb σ a)
  unit (ψ) : γ (𝒮.x ψ) = 𝒮.x (g ψ)

variable {𝓢 f e 𝒮}

def Chart.Maps (γ : 𝒮.G → 𝒮.G) (g : E → E) {V V'} (A : Chart 𝓢 f e 𝒮 V) (B : Chart 𝓢 f e 𝒮 V') : Prop := ∃ (i : A.X.F →ₒ B.X.F) (j : V →+ V'),
  (∀ s, i (A.hom s) = B.hom (γ s)) ∧ (∀ ψ, (j ψ).1 = g ψ) ∧ ∀ {D s}, s ∈ A.X.𝒜 D → UltraPower.map late i s ∈ B.X.𝒜 fun G => D (G.comp j)

end
end FormsAsCovers.Cover.Model
