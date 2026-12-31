import GaussianModel.FormsAsCovers.SheafTests.Complexes.IsomorphismClasses
import GaussianModel.FormsAsCovers.NearClass.ProductWithLine.Defs

noncomputable section

namespace FormsAsCovers.Near.Inverse

open CategoryTheory RamanujanBound RamanujanBound.Axes Tests Filter Topology MeasureTheory
open scoped ENNReal

variable {P : Type}

def weights (u : P × ℝ → ℝ) : Set ℝ := {t | ∀ p, BddBelow (.range fun υ => u (p, υ) - t * υ)}

def slice (u : P × ℝ → ℝ) (t : ℝ) (p : P) : ℝ := ⨅ υ, u (p, υ) - t * υ

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {G' B' S' : Type} [AddCommGroup G'] [DecidableEq G'] [Ring B'] [SetLike S' B'] [AddSubgroupClass S' B'] {𝒜' : G' → S'} [GradedRing 𝒜']
  {r r' : ℕ} {𝔸 : Axes 𝒜 r} {𝔸' : Axes 𝒜' r'} [Module ℝ G] [Module ℝ G'] (K : Cox 𝔸 P) (K' : Cox 𝔸' (P × ℝ)) (γ : G)

end FormsAsCovers.Near.Inverse
