import Mathlib
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup

noncomputable section

namespace PadicSections
namespace G
namespace HR

structure FrobeniusPointData where
  I : Type
  Pt : I → Type
  Dg : I → Set ℕ
  fr : (i : I) → ℕ → Equiv.Perm (Pt i)

abbrev PointTupleWithDegree (A : FrobeniusPointData) (r : ℕ) : Type := (i : A.I) × ℕ × (Fin r → A.Pt i)

end HR
end G
end PadicSections
