import GaussianModel.FormsAsCovers.ShearedStability.ProductOfLines.FibreProduct

noncomputable section

namespace FormsAsCovers.Shear
open CategoryTheory Limits Finset Real RamanujanBound RamanujanBound.Axes RamanujanBound.Slicing FormsAsCovers.Shear.Lines
open scoped UpperHalfPlane

abbrev IsProduct.value {V : Type*} [Category V] [Preadditive V] [HasZeroObject V] [HasShift V ℤ] [∀ n : ℤ, (shiftFunctor V n).Additive]
    [Pretriangulated V] {M : Type*} [Category M] [Preadditive M] [HasZeroObject M] [HasShift M ℤ] [∀ n : ℤ, (shiftFunctor M n).Additive]
    [Pretriangulated M] {k : Constants} {T : Cond M} {S : Cond V} {row : ℤ → M → V} (h : IsProduct k T S row) (n : ℤ)
    (E : T.P.FullSubcategory) : S.P.FullSubcategory := ⟨row n E.obj, (h.mem _).1 E.2 n⟩

end FormsAsCovers.Shear
