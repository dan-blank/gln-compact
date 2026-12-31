import AnabelianGeometry.Foundations.FundamentalGroups.MarkedLines.Defs

namespace PadicSections
namespace G
namespace MarkedLineTower₂

open B HR AffineCurveCorrespondences FermatCoverSystems Classical

noncomputable section

def Opb (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (Z : Set (G0 p)) (C : Subgroup (HE.GK K × G0 p)) : Prop := IsClosed (C : Set (HE.GK K × G0 p)) ∧ IsOpen {g : HE.GK K | ∃ g', (g, g') ∈ C} ∧
  (∀ q ∈ C, ∀ m n : ℕ, 1 ≤ m → (∀ c : HE.Cl K, c ^ p ^ m = c → q.1 c = c ^ p ^ n) → ∀ c : Ω0 p, c ^ p ^ m = c → q.2 c = c ^ p ^ n) ∧ IsOpen {g' : G0 p | ∃ g, (g, g') ∈ C} ∧ ∀ g', ((1 : HE.GK K), g') ∈ C ↔ g' ∈ Z

end

end MarkedLineTower₂
end G
end PadicSections
