import GaussianModel.SteinbergRankThree.Picard.Modules.LimitTerms
import GaussianModel.SteinbergRankThree.Picard.Modules.PairProduct

namespace SteinbergRankThree.Picard.Modules

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hodge Filter Topology Finset MeasureTheory

noncomputable section

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var} {ι κ Λ : Type}
  (W : Windows v ι Λ)

structure Signed where
  window : Finset Λ
  scale : ℝ
  root : ι → ℤˣ → Root Ω G P
  sites : ι → Set Site
  one_le : 1 ≤ scale
  apart : (W.sheaves window scale).Apart sites
  lies (i e) : (root i e).Lies v (sites i)
  width_eq (i e) : (root i e).frame.width = scale

namespace Signed

variable {W} (c : Signed W) (β : Profile G) (a : Λ)

@[simps] def pick (σ : ι → ℤˣ) : Choice W := { c with root i := c.root i (σ i), lies _ := c.lies .., width_eq _ := c.width_eq .. }

abbrev frame (i : ι) : Frame Ω G P := (W.sheaves c.window c.scale).frame a i

def unit (i : ι) (e : ℤˣ) : ℝ := β.area * ((W.sheaves c.window c.scale).unit i * c.scale ^ 2 * (c.root i e).unit)

variable {β a} (cell : IsCell S β) (m : a ∈ c.window)

include cell m

variable [Fintype ι]

end Signed

variable [Fintype ι] [DecidableEq ι] (𝓛 : LeafFamily v)

structure Flattens (β : Profile G) (𝓕 : Filter (Signed W)) : Prop where
  neBot : 𝓕.NeBot
  cell : IsCell S β
  large : Tendsto (fun c : Signed W => (c.window, c.scale)) 𝓕 (atTop.curry atTop)
  size : ∃ C, ∀ᶠ c in 𝓕, ∀ i e, exc (c.root i e).source (c.root i e).null ≤ C * (c.root i e).unit
  exact {h d} {t : Finset Λ → ℝ → ℕ → Fin h → Ω.Map Unit Unit} : (∀ᶠ D in atTop, IsRegular 𝓛 β (W.sheaves D) d (t D)) → ∀ σ, ∀ ε > 0, ∀ᶠ c in 𝓕,
    defect (t c.window c.scale) (fun a => (c.pick σ).sheaves.space (d a) ⊓ (c.pick σ).source) (fun a => (c.pick σ).termRelations β (d a)) ≤ ε * (c.pick σ).unit β

namespace Flattens

variable {W 𝓛} {β : Profile G} {𝓕 : Filter (Signed W)} (f : Flattens W 𝓛 β 𝓕) {𝒰 : Ultrafilter (Signed W)}

include f

theorem eventually {q : Finset Λ → ℝ → Prop} (k : ∀ᶠ D in atTop, ∀ᶠ s in atTop, q D s) : ∀ᶠ c in 𝓕, q c.window c.scale :=
  f.large.eventually (p := Function.uncurry q) (eventually_curry_iff.2 k)

variable (le : 𝒰 ≤ 𝓕) (σ : ι → ℤˣ)

include le

end Flattens

variable [IsRich Ω] [v.Pointed]

variable {W 𝓛}

end

end SteinbergRankThree.Picard.Modules
