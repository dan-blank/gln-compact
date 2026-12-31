import GaussianModel.FormsAsCovers.GenericFibre.Descent.Defs
import GaussianModel.FormsAsCovers.ShtukaSquare.NearlyRegularModules.Defs

noncomputable section
namespace FormsAsCovers.GenericFibreTheory
open CategoryTheory Limits RamanujanBound FormsAsCovers.Shear.Good ZeroObject

variable {M : Type*} [Category M] [Abelian M] {A B X Y Z : M}

def Subquot (A X : M) : Prop := ∃ (S : M) (i : S ⟶ X) (p : S ⟶ A), Mono i ∧ Epi p

namespace Subquot

theorem refl (X : M) : Subquot X X := ⟨X, 𝟙 X, 𝟙 X, inferInstance, inferInstance⟩
theorem sub (f : X ⟶ Y) [Mono f] : Subquot A X → Subquot A Y := fun ⟨S, i, p, _, e⟩ => ⟨S, i ≫ f, p, inferInstance, e⟩

theorem quot (f : X ⟶ Y) [Epi f] : Subquot A Y → Subquot A X :=
  fun ⟨_, i, p, _, _⟩ => ⟨_, pullback.fst f i, pullback.snd f i ≫ p, inferInstance, inferInstance⟩

theorem sum : Subquot A X → Subquot B Y → Subquot (A ⊞ B) (X ⊞ Y) :=
  fun ⟨_, i, p, _, _⟩ ⟨_, j, q, _, _⟩ => ⟨_, biprod.map i j, biprod.map p q, inferInstance, inferInstance⟩

theorem parts (h : Subquot A Y) (s : Short X Y Z) : ∃ A₁ A₂, Subquot A₁ X ∧ Subquot A₂ Z ∧ Short A₁ A A₂ := by
  obtain ⟨S, i, p, _, _⟩ := h
  obtain ⟨f, g, w, s⟩ := s
  have := s.mono_f
  obtain ⟨l, e⟩ := s.exact.lift' (kernel.ι (i ≫ g) ≫ i) (by simp)
  exact ⟨_, _, ⟨_, l, Abelian.factorThruImage (kernel.ι (i ≫ g) ≫ p), mono_of_mono_fac e, inferInstance⟩,
    ⟨_, Abelian.factorThruCoimage (i ≫ g), _, inferInstance, epi_of_epi_fac (cokernel.π_desc _ (p ≫ cokernel.π (kernel.ι (i ≫ g) ≫ p))
      ((Category.assoc ..).symm.trans (cokernel.condition _)))⟩, _, _, _, shortExact_kernel _⟩

end Subquot

variable [SemiLength M]

end FormsAsCovers.GenericFibreTheory
