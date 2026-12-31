import AnabelianGeometry.Foundations.GroupTheory.LowerCentralSeries.Levels

noncomputable section

namespace PadicSections
namespace G

variable {l : ℕ}

theorem t2Space_datum_group (D : SdDatum l) : T2Space D.E := by
  rw [IsTopologicalGroup.t2Space_iff_one_closed]
  have h := isClosed_connectedComponent (x := (1 : D.E))
  rwa [totallyDisconnectedSpace_iff_connectedComponent_singleton.mp inferInstance] at h

theorem placeElement_eq_generatorConjugate (D : SdDatum l) (H : Subgroup D.E) (hJ : sdJ D ≤ H) (w : D.E) :
    placeElement₂ H (sdGen D none) w = generatorConjugate D w := by
  have hmem : w * D.de ^ 1 * w⁻¹ ∈ H := by
    rw [pow_one]; exact hJ (generatorConjugate_mem D w)
  have hs : sInf {e : ℕ | 1 ≤ e ∧ w * D.de ^ e * w⁻¹ ∈ H} = 1 := by
    apply le_antisymm
    · exact Nat.sInf_le (show 1 ∈ {e : ℕ | 1 ≤ e ∧ w * D.de ^ e * w⁻¹ ∈ H} from ⟨le_rfl, hmem⟩)
    · exact (Nat.sInf_mem (s := {e : ℕ | 1 ≤ e ∧ w * D.de ^ e * w⁻¹ ∈ H}) ⟨1, le_rfl, hmem⟩).1
  show w * D.de ^ sInf {e : ℕ | 1 ≤ e ∧ w * D.de ^ e * w⁻¹ ∈ H} * w⁻¹ = _
  rw [hs, pow_one]
  rfl

end G
end PadicSections

end
