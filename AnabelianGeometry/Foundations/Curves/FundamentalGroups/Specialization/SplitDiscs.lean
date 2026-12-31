import Mathlib
import AnabelianGeometry.Foundations.Curves.FundamentalGroups.Specialization.Statements

noncomputable section

open Polynomial

namespace PadicSections
namespace K
namespace SectionsConjugateGluing

variable {Om F E : Type} [Field Om] [Field F] [Field E] [Algebra Om F] [Algebra F E] {p : ℕ}

def conj (ψ : MaximalProPGaloisGroup Om F E p) (t : S3M Om F E p ≃+* S3M Om F E p) :
    S3M Om F E p ≃+* S3M Om F E p :=
  (ψ.symm.toRingEquiv.trans t).trans ψ.toRingEquiv

theorem conj_apply (ψ : MaximalProPGaloisGroup Om F E p) (t : S3M Om F E p ≃+* S3M Om F E p) (m) :
    conj ψ t m = ψ (t (ψ.symm m)) := rfl

end SectionsConjugateGluing
end K
end PadicSections

end
