import AnabelianGeometry.HilbertianFields.GroupStatements
import AnabelianGeometry.HilbertianFields.AbsoluteValueStatements
namespace HilbertianFields
def HilbertianIffRootlessHilbertian : Prop := ∀ (K : Type) [Field K], Hilbertian K ↔ RootlessHilbertian K
end HilbertianFields
