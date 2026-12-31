import Mathlib
import AnabelianGeometry.Foundations.Statements.MarkedCurves.GenusZero

noncomputable section

namespace PadicSections
namespace G
namespace ConstantsGaloisStable

open HR

variable {p : ℕ} {K : Type} [Field K]

theorem charP_cl (ka : Type) [Field ka] [CharP ka p] [Algebra ka K] : CharP (HE.Cl K) p :=
  charP_of_injective_ringHom (f := (algebraMap K (HE.Cl K)).comp (algebraMap ka K))
    ((algebraMap K (HE.Cl K)).injective.comp (algebraMap ka K).injective) p

end ConstantsGaloisStable
end G
end PadicSections
