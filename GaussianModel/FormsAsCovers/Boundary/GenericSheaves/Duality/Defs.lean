import GaussianModel.FormsAsCovers.Boundary.GenericSheaves.Defs

noncomputable section

namespace FormsAsCovers.Boundary.Long.Mirror

def form {E : Type} [Field E] [NumberField E] {k : ℕ} (φ : RamanujanBound.Cusp.GA k E → ℂ) (g : RamanujanBound.Cusp.GA k E) : ℂ := φ (Grand.Cusp.dual g)

end FormsAsCovers.Boundary.Long.Mirror
