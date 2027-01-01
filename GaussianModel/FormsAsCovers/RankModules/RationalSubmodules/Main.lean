import GaussianModel.FormsAsCovers.RankModules.Charts.GoodSubsheaves
import GaussianModel.FormsAsCovers.RankModules.RationalSubmodules.LowerPartClosure
import GaussianModel.FormsAsCovers.RankModules.WildModules.Defs

noncomputable section
namespace FormsAsCovers.Labels
open CategoryTheory Limits RamanujanBound GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples Filter Topology Twists
open GaussianFoundations.Galois (SitedFieldEmbedding)

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [IsTriangulated D] {σ : Stability D} {J : Type} [Fintype J] {β β' γ ζ : ℝ} {size steps : ℝ → ℕ} {r : ℕ}
  (P : Perfect D r) (W : Twists σ J β size) (M : D)

def Twists.head : W.total M ⟶ M := biproduct.π _ W.first ≫ W.unit.hom.app M

structure Acting extends P.Sections M where
  total {a b : ℝ} : sec a b → ((P.T a).obj (W.total M) ⟶ (P.T b).obj (W.total M))
  head {a b} (s : sec a b) : total s ≫ (P.T b).map (W.head M) = (P.T a).map (W.head M) ≫ s.1

variable {P W M}

namespace Acting
variable (S : Acting P W M)

def Commutes (u : W.total M ⟶ W.total M) : Prop := ∀ ⦃a b⦄ (s : S.sec a b), S.total s ≫ (P.T b).map u = (P.T a).map u ≫ S.total s

end Acting

variable {k N : Lin} [Tensor k] [Complete k] [Products k] [Sited N] {ι I : Type} {𝒱 : Filter I} [𝒱.NeBot]

structure IsPure (Φ : LimChart (W.total M) N σ 𝒱) (K : Kron k ι) (j : SitedFieldEmbedding k N) (𝓕 : Filter (Acting P W M)) : Prop where
  fit : ∃ β steps, P.Fits σ β steps
  complete : Shear.IsComplete σ
  bdd (b) : ∃ C, ∀ E, σ.mass ((P.T b).obj E) ≤ C * σ.mass E
  last : W.T W.last = P.T 1
  regular : W.Regular M
  first_mem : ∀ᶠ S in 𝓕, S.Commutes (W.act M (𝟙 (W.T W.first)))
  sec_mem : ∀ s ∈ W.sec W.first W.last, ∀ᶠ S in 𝓕, S.Commutes (W.act M s)
  p : K.p.map j.toHom = oper Φ fun _ => 𝟙 (W.T W.first)
  q : K.q.map j.toHom = oper Φ fun _ => 𝟙 (W.T W.last)
  sec {a b} (s) : (∀ i, s i ∈ W.sec a b) → ∃ x ∈ own K.toMod, x.map j.toHom = oper Φ s
  full : ∀ x ∈ off K.ring K.spare, ∃ u : I → _, (∀ i, ∀ᶠ S in 𝓕, S.Commutes (u i)) ∧ Φ.op u = x.map j.toHom

end FormsAsCovers.Labels
