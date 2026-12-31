import AnabelianGeometry.Foundations.Statements.Correspondences.SingleClosure

namespace PadicSections
namespace G
namespace FermatCoverSystems

open B HR AffineCurveCorrespondences

noncomputable section

section
variable (p : ℕ) [Fact p.Prime] (N : ℕ)
abbrev K0 : Type := RatFunc (ZMod p)
abbrev Ω0 : Type := HE.Cl (K0 p)
abbrev G0 : Type := HE.GK (K0 p)
abbrev k0 : Type := kF (K := K0 p) p
def TakesValueAt (w : ValuationSubring (Ω0 p)) (y : Ω0 p) (v : Option (k0 p)) : Prop := v.elim (1 < w.valuation y) fun c => w.valuation (y - (c : Ω0 p)) < 1
end
end

end FermatCoverSystems
end G
end PadicSections
