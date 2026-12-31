import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.AddingPlace.PlaceBelow
import AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.GaloisStatements
import AnabelianGeometry.Foundations.Curves.ReductionLifting.UnramifiedTransitive

noncomputable section

namespace PadicSections
namespace G

open B

section
variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}

theorem exists_towerPlace_comap_eq (S : Set (HPlace k L)) (V : HPlace k L) :
    ∃ W : towerPlace k L A l S, W.1.comap (algebraMap L _) = V.1 := by
  letI : Algebra k (twT k L A l S) := ((algebraMap L _).comp (algebraMap k L)).toAlgebra
  haveI : IsScalarTower k L (twT k L A l S) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨P, hP⟩ := exists_place_comap_eq₅ (K := k) (F := L) (F' := twT k L A l S) V
  exact ⟨⟨P.1, P.2.2, fun c => P.2.1 c⟩, hP⟩

end

end G
end PadicSections

end
