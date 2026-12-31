import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.Monoidal.Action.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.Analysis.SpecificLimits.Basic

namespace Maass.Varieties.Printed.Divisors.Hall
open CategoryTheory Limits MonoidalCategory MonoidalRightAction
noncomputable section

variable {C D : Type*} [Category C] [Category D] [Abelian D]

variable (D) in
class Ranked where
  rank : D → ℝ
  nonneg (X) : 0 ≤ rank X
  add {S : ShortComplex D} : S.ShortExact → rank S.X₂ = rank S.X₁ + rank S.X₃

export Ranked (rank)

variable [Ranked D] {A B X Y Z : D}

theorem rank_of_mono (f : X ⟶ Y) [Mono f] : rank Y = rank X + rank (cokernel f) :=
  Ranked.add (S := .mk f (cokernel.π f) (by simp)) ⟨ShortComplex.exact_cokernel f⟩

theorem le_of_mono (f : X ⟶ Y) [Mono f] : rank X ≤ rank Y := rank_of_mono f ▸ le_add_of_nonneg_right (Ranked.nonneg _)

theorem rank_biprod (X Y : D) : rank (X ⊞ Y) = rank X + rank Y := Ranked.add (ShortComplex.Splitting.ofHasBinaryBiproduct X Y).shortExact

theorem rank_zero (h : IsZero X) : rank X = 0 := by
  simpa using Ranked.add (S := .mk (𝟙 X) (𝟙 X) (h.eq_of_src ..)) ⟨ShortComplex.exact_of_isZero_X₂ _ h⟩

def ran (f : X ⟶ Y) : ℝ := rank (image f)

theorem ran_nonneg (f : X ⟶ Y) : 0 ≤ ran f := Ranked.nonneg _

theorem ran_eq {f : X ⟶ Z} (e : X ⟶ Y) (m : Y ⟶ Z) [Epi e] [Mono m] (h : e ≫ m = f) : ran f = rank Y :=
  have := strongEpi_of_epi e
  le_antisymm (le_of_mono (image.isoStrongEpiMono e m h).inv) (le_of_mono (image.isoStrongEpiMono e m h).hom)

theorem nullity (f : X ⟶ Y) : rank X = rank (kernel f) + ran f := by rw [ran_eq _ _ (Abelian.coimage.fac f), rank_of_mono (kernel.ι f)]

theorem ran_le (f : X ⟶ Y) : ran f ≤ rank X := nullity f ▸ le_add_of_nonneg_left (Ranked.nonneg _)

theorem ran_le_right (f : X ⟶ Y) (g : Y ⟶ Z) : ran (f ≫ g) ≤ ran g := le_of_mono (image.preComp f g)

theorem ran_mono (f : X ⟶ Y) [Mono f] : ran f = rank X := ran_eq (𝟙 X) f (by simp)

theorem ran_epi_comp (f : X ⟶ Y) (g : Y ⟶ Z) [Epi f] : ran (f ≫ g) = ran g := ran_eq (f ≫ factorThruImage g) (image.ι g) (by simp)

theorem ran_comp_mono (f : X ⟶ Y) (g : Y ⟶ Z) [Mono g] : ran (f ≫ g) = ran f := ran_eq (factorThruImage f) (image.ι f ≫ g) (by simp)

theorem sylvester (j : A ⟶ X) (f : X ⟶ Y) (z : j ≫ f = 0) : ran j + ran f ≤ rank X := by
  have := ran_le_right (kernel.lift f j z) (kernel.ι f)
  rw [kernel.lift_ι, ran_mono (kernel.ι f)] at this
  linarith [nullity f]

theorem frobenius (j : A ⟶ X) (f : X ⟶ Y) (p : Y ⟶ Z) (z : j ≫ f ≫ p = 0) : ran (j ≫ f) + ran (f ≫ p) ≤ ran f := by
  have := sylvester (j ≫ factorThruImage f) (image.ι f ≫ p) (by simpa)
  rwa [← ran_comp_mono _ (image.ι f), ← ran_epi_comp (factorThruImage f), Category.assoc, image.fac, image.fac_assoc] at this

variable [Abelian C] [Ranked C] [MonoidalCategory C] [MonoidalRightAction C D]

variable (C D) in
class Acts : Prop where
  rank_eq (X : D) (W : C) : rank (X ⊙ᵣ W) = rank X * rank W
  mono {X Y : D} (f : X ⟶ Y) [Mono f] (W : C) : Mono (f ⊵ᵣ W)
  epi {X Y : D} (f : X ⟶ Y) [Epi f] (W : C) : Epi (f ⊵ᵣ W)
  zero_left (X Y : D) (W : C) : (0 : X ⟶ Y) ⊵ᵣ W = 0
  zero_right (X : D) (V W : C) : X ⊴ᵣ (0 : V ⟶ W) = 0

attribute [instance] Acts.mono Acts.epi
attribute [simp] Acts.zero_left Acts.zero_right

end
end Maass.Varieties.Printed.Divisors.Hall
