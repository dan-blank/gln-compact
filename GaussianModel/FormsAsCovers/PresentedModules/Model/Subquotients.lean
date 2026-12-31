import GaussianModel.FormsAsCovers.GenericFibre.RationalModel.Main
import GaussianModel.FormsAsCovers.GenericFibre.Descent.SuperadditiveLowerBound

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace FormsAsCovers.Language.Model
open CategoryTheory.Limits hiding span
open CategoryTheory RamanujanBound RamanujanBound.OfObject GaussianFoundations FormsAsCovers.Tuples FormsAsCovers.GenericFibreTheory ZeroObject
open FormsAsCovers.Shear.Good (Short)

variable {C : Type} [SmallCategory C] [Abelian C] [Length C] {𝓜 : Type*} [Category 𝓜] [Abelian 𝓜] [Length 𝓜] {M P Q T : 𝓜}

theorem span_le_iff {A B O : C} {f : A ⟶ O} {g : B ⟶ O} : span f ≤ span g ↔ f ≫ cokernel.π g = 0 := by
  rw [← range_le_iff]
  exact ⟨fun h y => (mem_span (x := fun _ => _)).1 (h (mem_span.2 ⟨y, rfl⟩)), fun h x m => (mem_span.1 m).elim fun y e => mem_span.2 (e ▸ h y)⟩

theorem span_comp_le {A B O : C} (f : A ⟶ B) (g : B ⟶ O) : span (f ≫ g) ≤ span g := span_le_iff.2 (by simp)

theorem span_epi_comp {A B O : C} (f : A ⟶ B) [Epi f] (g : B ⟶ O) : span (f ≫ g) = span g :=
  (span_comp_le ..).antisymm (span_le_iff.2 (zero_of_epi_comp f (by rw [← Category.assoc, cokernel.condition])))

variable (F : 𝓜 ⥤ C) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] [Scales F 1] {A B X Y : (lin (F.obj M)).Sub Unit}

def IsSub (X : (lin (F.obj M)).Sub Unit) : Prop := ∃ (P : 𝓜) (f : P ⟶ M), span (F.map f) = X

theorem exists_pick (X : (lin (F.obj M)).Sub Unit) : ∃ P : Subobject M, IsSub F X → span (F.map P.arrow) = X := by
  by_cases h : IsSub F X
  · obtain ⟨P, f, rfl⟩ := h
    exact ⟨imageSubobject f, fun _ => by rw [← span_epi_comp (F.map (factorThruImageSubobject f)), ← F.map_comp, imageSubobject_arrow_comp]⟩
  · exact ⟨⊥, h.elim⟩

def pick (X : (lin (F.obj M)).Sub Unit) : Subobject M := (exists_pick F X).choose

variable {F}

theorem span_map_desc (f : P ⟶ M) (g : Q ⟶ M) : span (F.map (biprod.desc f g)) = span (F.map f) ⊔ span (F.map g) := by
  simpa [chart] using ((chart _).comap F (.refl _)).sub_desc f g

theorem IsSub.sup : IsSub F X → IsSub F Y → IsSub F (X ⊔ Y) := fun ⟨_, f, a⟩ ⟨_, g, b⟩ => ⟨_, biprod.desc f g, a ▸ b ▸ span_map_desc f g⟩

variable [p : Fact (0 < len (F.obj M))]

variable {t : 𝓜 → ℝ} {L : ℝ} (h : IsWild t L)
include h

end FormsAsCovers.Language.Model
