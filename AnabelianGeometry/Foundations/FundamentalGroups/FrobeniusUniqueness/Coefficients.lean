import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusUniqueness.LimitAlongPlaces
import AnabelianGeometry.Foundations.FundamentalGroups.OpenSubgroupField.Statements

noncomputable section

namespace PadicSections
namespace G
namespace ReductionCoefficientVectors

open B TowerReductionStatements ReductionAlongGoodPlaces FrattiniFrame

section Lim

variable {p l g : ℕ} {n : ℕ} {K : Type} [Field K] {L A : Type} [Field L] [Field A] [Algebra (HE.Cl K) L]
  [Algebra L A] {S : Fin n → HPlace (HE.Cl K) L} {t : L} {U : Ultrafilter ℕ}

abbrev ConstantUltrapower (p : ℕ) (K : Type) [Field K] (U : Ultrafilter ℕ) : Type := UltralimitFunctionField.UP U (fun _ : ℕ => HR.kF (K := K) p)

def Sst (R : RedSeq (A := A) p l g S t) (Sf : Type) [Field Sf] [Algebra (ConstantUltrapower p K U) Sf]
    (pl : (∀ i, HPlace (HR.kF (K := K) p) (R.L' i)) → HPlace (ConstantUltrapower p K U) Sf) : Fin n → HPlace (ConstantUltrapower p K U) Sf :=
  fun c => pl (fun i => R.S' i c)

end Lim

end ReductionCoefficientVectors
end G
end PadicSections
