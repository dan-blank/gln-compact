import GaussianModel.Foundations.Categories.StrictConstants.Realisation

noncomputable section
namespace GaussianFoundations.Cat.Sorts
open CategoryTheory Limits MonoidalCategory Function Filter Statement Bridge
variable {S D : Type} [SmallCategory D] [Abelian D] [MonoidalCategory D] [SymmetricCategory D] [Numbers D] [Statement.Rules D]
  [SmallCategory S] [MonoidalCategory S] [SymmetricCategory S] {ι : S ⥤ D} [ι.Monoidal] [Sorted ι] {U U' V V' Q Q' W : S} {Z : Flow}
  {A : Z → Subobject (ι.obj W)} {σ : OnSums ι A} {Y : Subobject (ι.obj U)} {f : ι.obj U ⟶ ι.obj U'}

@[simp] theorem preimg_id {E : D} (X : Subobject E) : preimg (𝟙 E) X = X := ext_elems (by simp)

def Realisation.frame (ρ : Realisation ι U V) (e : V ≅ V') : Realisation ι U V' :=
  { ρ with m i := ρ.m i ≫ e.hom, spec := ⟨Sorted.const _, (adds_iso _ (ι.map e.inv)).trans ρ.spec.rank⟩
           injective := by simpa only [ι.map_comp] using inj_comp ρ.injective (ι.map e.hom) }

end GaussianFoundations.Cat.Sorts
