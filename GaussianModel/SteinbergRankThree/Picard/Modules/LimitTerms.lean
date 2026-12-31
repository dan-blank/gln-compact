import GaussianModel.SteinbergRankThree.Picard.Modules.HomologyRank
import GaussianModel.SteinbergRankThree.Picard.Modules.SingleFactor

namespace SteinbergRankThree.Picard.Modules

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset

noncomputable section

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var} {ι κ Λ : Type}
  (W : Windows v ι Λ)

structure Choice where
  window : Finset Λ
  scale : ℝ
  root : ι → Root Ω G P
  sites : ι → Set Site
  one_le : 1 ≤ scale
  apart : (W.sheaves window scale).Apart sites
  lies (i) : (root i).Lies v (sites i)
  width_eq (i) : (root i).frame.width = scale

structure IsGraph (T T' : Frame Ω G P) (s : ℝ) (U : Set G) (θ : ℝ) (X : Ω.Sub Unit) : Prop where
  «on» : On (T.sites ∪ T'.sites) X
  le {ψ : Profile G} : (∀ g, ψ g ≤ U.indicator (fun _ => θ) g) → X ≤ T.D T' (s • ψ)
  ge {ψ : Profile G} : (∀ g ∈ closure U, θ < ψ g) → T.D T' (s • ψ) ≤ X

open Function in
structure Windows.HasExactLeafNets [DecidableEq ι] (𝓛 : LeafFamily v) : Prop where
  whole : ∀ a ∈ W.good, ∃ b ∈ W.good, ∀ᶠ D in atTop, ∀ᶠ s in atTop, letI M := W.sheaves D s
    M.frame b = M.frame a ∧ M.space b = ⨅ i, (M.frame a i).space
  exact : ∀ᶠ β in thin G, ∀ a ∈ W.good, ∀ᶠ D in atTop, ∀ J : ι → ℕ, ∃ C, ∃ N ∈ thin G, ∀ᶠ s in atTop, ∀ b : ∀ i, Branch 𝓛 (J i), (W.sheaves D s).Suits b s C N →
    ∀ k : ∀ i, Fin (J i) → ℕ, (∀ i j, k i j + 𝓛.h ≤ ((b i).leaf j).length) → ∀ i j, Exact (fun e => ((b i).leaf j).op (k i j + e))
      (fun e => (W.sheaves D s).forest b (update k i (k i + Pi.single j e)) a) (fun e => (W.sheaves D s).sheafRelations (s • β) b (update k i (k i + Pi.single j e)) a) 0

variable [Fintype ι]

namespace Choice

variable {W} (c : Choice W) (β : Profile G) (a : Λ)

abbrev sheaves : Sheaves v ι Λ := W.sheaves c.window c.scale

def source : Ω.Sub Unit := univ.inf fun i => (c.root i).source

def termRelations : Ω.Sub Unit := univ.sup fun i => (c.root i).rootRelations (c.sheaves.frame a i) (c.scale • β)

def unit : ℝ := ∏ i, β.area * (c.sheaves.unit i * c.scale ^ 2 * (c.root i).unit)

def rank : ℝ := exc (c.sheaves.space a ⊓ c.source) (c.termRelations β a) / c.unit β

end Choice

variable [DecidableEq ι]

structure IsLimit (𝓛 : LeafFamily v) (β : Profile G) (𝒰 : Ultrafilter (Choice W)) (R : Λ → ℝ) : Prop where
  cell : IsCell S β
  large : Tendsto (fun c : Choice W => (c.window, c.scale)) 𝒰 (atTop.curry atTop)
  size : ∃ C, ∀ᶠ c : Choice W in 𝒰, ∀ i, exc (c.root i).source (c.root i).null ≤ C * (c.root i).unit
  rank (a) : Tendsto (fun c : Choice W => c.rank β a) 𝒰 (𝓝 (R a))
  exact {h d} {t : Finset Λ → ℝ → ℕ → Fin h → Ω.Map Unit Unit} : (∀ᶠ D in atTop, IsRegular 𝓛 β (W.sheaves D) d (t D)) → ∀ ε > 0, ∀ᶠ c : Choice W in 𝒰,
    defect (t c.window c.scale) (fun a => c.sheaves.space (d a) ⊓ c.source) (fun a => c.termRelations β (d a)) ≤ ε * c.unit β

variable {W} {𝓛 : LeafFamily v} {β : Profile G} {𝒰 : Ultrafilter (Choice W)} {R : Λ → ℝ}

namespace Choice

omit [DecidableEq ι]

variable (c : Choice W)

theorem disjoint : Disjoint c.sheaves.sites (⋃ i, c.sites i) := Set.disjoint_iUnion_right.2 c.apart.apart

end Choice

namespace IsLimit

variable (x : IsLimit W 𝓛 β 𝒰 R)

include x

theorem eventually {p : Finset Λ → ℝ → Prop} (k : ∀ᶠ D in atTop, ∀ᶠ s in atTop, p D s) : ∀ᶠ c : Choice W in 𝒰, p c.window c.scale :=
  x.large.eventually (p := Function.uncurry p) (eventually_curry_iff.2 k)

theorem mem (a) : ∀ᶠ c : Choice W in 𝒰, a ∈ c.window :=
  x.eventually (p := fun D _ => a ∈ D) ((eventually_ge_atTop {a}).mono fun _ m => .of_forall fun _ => singleton_subset_iff.1 m)

end IsLimit

end

end SteinbergRankThree.Picard.Modules
