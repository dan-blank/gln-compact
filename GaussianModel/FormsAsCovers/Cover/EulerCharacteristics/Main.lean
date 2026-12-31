import GaussianModel.FormsAsCovers.Cover.EulerCharacteristics.IntersectionNumbers
import GaussianModel.FormsAsCovers.Cover.EulerCharacteristics.StructureSheaf

noncomputable section

namespace FormsAsCovers.Cover.Thick
open Grand Grand.Limit FormsAsCovers.Graph FormsAsCovers.Tests FormsAsCovers.Tests.Sheaves FormsAsCovers.Period Filter Topology
open GaussianFoundations.Rules (mass)

variable {P : Type} {T : Sheaves P} {O : T.Ob} {χ : T.Ob → ℝ} {E J U V g : P → ℝ}

variable {d : ℕ} [Meets d P]

namespace IsStructure
variable (h : IsStructure T χ O)
include h

theorem cone (e : T.Eff E) (M) : χ (T.cone E M) = χ M - χ (T.twist (-E) M) := eq_sub_of_add_eq' ((h.test ⊤).1 (T.ext_cone e M) trivial trivial trivial).symm

end IsStructure

variable {F ι : Type} [Field F] [NumberField F] {Z : GaussianFoundations.Flow} {B : Boxes F Z ι} {𝒯 : AddSubmonoid (Z → ℝ)} (D : Period.Base B (total P) 𝒯) (slow : P → ℝ)

variable {D slow} {θ : Z → ℝ}

theorem exists_le (J) (m : θ ∈ D.thetas ∧ 0 ≤ θ) : ∃ k ≥ (0 : ℝ), ∀ p, (D.fibre J ⊓ D.theta θ) p ≤ k * D.special (B.prime J) p :=
  let ⟨k, p, l⟩ := (D.cuts (B.prime J) m).meet
  ⟨k, p, fun x => le_of_abs_le (l x)⟩

end FormsAsCovers.Cover.Thick
