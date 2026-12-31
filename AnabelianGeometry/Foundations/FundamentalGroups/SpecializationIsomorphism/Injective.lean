import Mathlib
import AnabelianGeometry.Foundations.FieldTheory.ConjugationContinuity.TowerGalois
import AnabelianGeometry.Foundations.Valuations.ConjugatePlaces.SameValuationRing
import AnabelianGeometry.Foundations.FundamentalGroups.Specialization.Statement
import AnabelianGeometry.Foundations.Valuations.GaussValuation.Factorization
import AnabelianGeometry.Foundations.FundamentalGroups.ProLSurjection.Hyperbolicity
import AnabelianGeometry.Foundations.TraceFormula.FiniteLevels.FreeProLGroup
import AnabelianGeometry.Foundations.FundamentalGroups.KummerCharacters.OpenKernels
import AnabelianGeometry.Foundations.FieldTheory.KummerMatching.ConstantSubfield
import AnabelianGeometry.Foundations.ClassFieldTheory.UnramifiedCharacterLifting.PicardDivisible

noncomputable section

namespace PadicSections
namespace G
namespace HR

theorem closureConstants_kF {K : Type} [Field K] (p : ℕ) [Fact p.Prime] [CharP (HE.Cl K) p] :
    kF (K := K) p = ConstantSubfieldAlgClosed.kSub (F := K) p := by
  unfold kF
  have : HE.kSet (K := K) p = (ConstantSubfieldAlgClosed.kSub (F := K) p : Set (HE.Cl K)) := rfl
  rw [this, Subfield.closure_eq]

end HR
end G
end PadicSections
