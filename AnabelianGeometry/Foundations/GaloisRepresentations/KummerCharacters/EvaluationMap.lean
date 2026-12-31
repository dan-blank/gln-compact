import AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup

noncomputable section

namespace PadicSections
namespace G

open HE

variable {K : Type} [Field K] (D : Datum K)

theorem charP_algClosure_of_algebra₂ (p : ℕ) (ka : Type) [Field ka] [CharP ka p] [Algebra ka K] :
    CharP (Cl K) p := by
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  exact charP_of_injective_algebraMap (algebraMap K (Cl K)).injective p

end G
end PadicSections
