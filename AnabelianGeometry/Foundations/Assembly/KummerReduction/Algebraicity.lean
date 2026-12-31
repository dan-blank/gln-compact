import Mathlib
import AnabelianGeometry.Foundations.Assembly.KummerReduction.Statements
import AnabelianGeometry.Foundations.Algebra.FrobeniusModels.Axioms

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open HE


variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

abbrev LetterTuple (X : Src K) : Type := Idx X.J X.t → Fin (qq X)

def hx (X : Src K) (x : Idx X.J X.t → ℕ) : K := ∏ i, X.h i ^ x i

abbrev WittRingOfSource (X : Src K) (om : TeichmullerMapData X.k p) : Type := TeichmullerWittSubring X.k om (qq X)

abbrev SiV (X : Src K) : Type := Fin 3 → Fin (qq X)

def IsAdditiveModMaximalIdeal {k : Type} [Field k] (om : TeichmullerMapData k p) : Prop :=
  ∀ x y, ‖om.om (x + y) - om.om x - om.om y‖ < 1

variable {X : Src K} {om : TeichmullerMapData X.k p} {W0 : Subring (PadicAlgCl p)}

end KummerReductionSourceData
end G
end PadicSections
