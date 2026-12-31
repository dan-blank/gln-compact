import AnabelianGeometry.Foundations.Statements.FreeGroups.NonconstantTripod
import AnabelianGeometry.Foundations.Statements.MarkedExtensions.Basic
import AnabelianGeometry.Foundations.FundamentalGroups.ProLQuotient.AdmissibleSubgroups
import AnabelianGeometry.Foundations.Statements.Places.Basic

namespace PadicSections
namespace G
namespace PuncturedLineSections

open B HR AffineCurveCorrespondences

noncomputable section

section
variable {K : Type} [Field K] (p l : ℕ) {n : ℕ} (a : Fin n → Option (HE.Cl K)) (o : Fin n → ℕ)
def OrbifoldRelations : Subgroup (MarkedLineGaloisGroup l a) := Ncl {σ : MarkedLineGaloisGroup l a | ∃ (i : Fin n) (P : TowerPlaceOfMarkedLine l a) (τ : MarkedLineGaloisGroup l a), TowerPlaceLiesOverPoint l a (a i) P ∧ τ ∈ twStab P ∧ σ = τ ^ o i}
end
end

end PuncturedLineSections
end G
end PadicSections
