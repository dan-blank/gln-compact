import AnabelianGeometry.Foundations.Statements.FermatCovers.Main

namespace PadicSections
namespace G
namespace MarkedLineTower₂

open B HR AffineCurveCorrespondences FermatCoverSystems Classical

noncomputable section

structure MarkedLine₃ (p : ℕ) [Fact p.Prime] where
  n : Option (k0 p) → ℕ
  a : ℕ
  Z : Cv (K0 p)

section
variable {p : ℕ} [Fact p.Prime] (O : MarkedLine₃ p)

def MarkedLine₃.MarkedLineKernelSubgroup : Subgroup (G0 p) := (Subgroup.closure (GeometricProLKernelSet p 2 O.Z ∪ {g | ∃ (w : ValuationSubring (Ω0 p)) (i : G0 p) (v : Option (k0 p)), TakesValueAt p w (yy p) v ∧ HE.InertAt i w ∧ g = i ^ O.n v})).topologicalClosure

def MarkedLine₃.T : Set (Ω0 p) := {x | ∀ g ∈ O.MarkedLineKernelSubgroup, g x = x}

end

end

end MarkedLineTower₂
end G
end PadicSections
