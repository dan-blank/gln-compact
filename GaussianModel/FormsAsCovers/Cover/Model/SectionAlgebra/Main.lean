import GaussianModel.FormsAsCovers.Cover.Model.SectionAlgebra.ConvexDivisorSections
import GaussianModel.FormsAsCovers.Cover.Model.SectionAlgebra.CompositumVarieties
import GaussianModel.FormsAsCovers.Period.Divisors.Compositum
import GaussianModel.FormsAsCovers.ShtukaGraph.Measure.ToricNumberLimits

namespace FormsAsCovers.Cover.Model
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Filter FormsAsCovers.Powers FormsAsCovers.Graph Grand.Limit
open Grand.Volume (Exact)
open Grand.Variety (late emb HasPoints)
open FormsAsCovers.Tests (Stage)
open scoped Grand.Volume
noncomputable section
variable {Γ P E : Type} [Group Γ] [MulAction Γ P] [AddCommGroup E] {d m : ℕ} [Meets d P]

structure Sections (K : Type) [OpField K] {F : Type} [OpField F] (val : P → Val E) (Mono : E → (ℕ → F) → Prop) (σ : Γ → F →ₒ F) (move : Γ → E →+ E) where
  A : Type
  [ring : Ring A]
  [action : MulSemiringAction Γ A]
  all : Tests.Filtration (allConvex P) (d + 1) A
  whole : all.X = 0
  smul_mem (g : Γ) {D s} : s ∈ all.sec D → g • s ∈ all.sec (D <| g⁻¹ • ·)
  lim : UltraPower F late →+* A
  injective : Function.Injective lim
  smul_lim (g : Γ) (a) : g • lim a = lim (UltraPower.map late (σ g) a)
  lim_mem {φ a} : Mono φ a → lim (.mk late a) ∈ all.sec (val · φ)
  unit : AddChar E A
  commute (φ s) : Commute (unit φ) s
  smul_unit (g : Γ) (φ) : g • unit φ = unit (move g φ)
  unit_mem (φ) : unit φ ∈ all.sec (val · φ)
  tower {u : Set (P → ℝ)} {t : Set (A × (P → ℝ))} : u.Countable → u ⊆ units P → t.Countable → (∀ p ∈ t, p.1 ∈ all.sec p.2) →
    ∃ (S : ℕ → Stage K P) (big : _) (π : A ≃+* (Stage.tower S big).Ring), (∀ v ∈ u, ∀ᶠ n in late, (S n).Has v) ∧
      (∀ p ∈ t, π p.1 ∈ (Stage.tower S big).sec p.2) ∧ ∀ D s, π s ∈ (Stage.tower S big).sec D → s ∈ all.sec D

attribute [instance] Sections.ring Sections.action

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] {k : SubField Ω} [Exact k] {J : Type} [Fintype J] [DecidableEq J] {𝓕 : J → Powers.Factor} {φ : Powers.Flow k}
  {𝓚 : Compositum 𝓕 φ} {R : ∀ j, (𝓕 j).Ruler} {𝓢 : 𝓚.smallness.Stable late (𝓚.ruler R)} [Module ℚ E] {f : E →+ ∀ j, (𝓕 j).E}

end
end FormsAsCovers.Cover.Model
