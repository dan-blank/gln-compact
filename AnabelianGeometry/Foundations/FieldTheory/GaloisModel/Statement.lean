import AnabelianGeometry.Foundations.Statements.DigitWordLemma.Defs

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open HE KummerReductionSourceData TruncatedWittModel

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] (X : Src K) (om : TeichmullerMapData X.k p) [NeZero (qq X)]
  (Gt : HzMdG.Geo (WittRingOfSource X om) (p : WittRingOfSource X om) (Idx X.J X.t) (qq X))
  (Kt : IntermediateField K (AlgebraicClosure K)) (yt : Kt) (Fs : Finset X.k) (ht : Idx X.J X.t → Kt)
  (ist : Idx X.J X.t) (b : ℕ)

def hpt (x : Idx X.J X.t → ℕ) : Kt := ∏ i, ht i ^ x i

end

end Hzk
end G
end PadicSections
