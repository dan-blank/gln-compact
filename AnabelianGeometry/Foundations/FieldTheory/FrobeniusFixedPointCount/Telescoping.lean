import Mathlib
import AnabelianGeometry.Foundations.FieldTheory.FrobeniusFixedPointCount.TraceNorm
import AnabelianGeometry.Foundations.FieldTheory.FrobeniusFixedPointCount.FiniteSubfield

noncomputable section

namespace PadicSections
namespace G
namespace ArtinSchreierTelescoping

variable {F : Type} [Field F] [Fintype F] {p : ℕ} [Fact p.Prime] [CharP F p]

lemma exists_zmod (v : AlgebraicClosure F) (hv : v ^ p = v) :
    ∃ a : ZMod p, (((a.val : ℕ)) : AlgebraicClosure F) = v := by
  have := FrobeniusTraceNormPow.charP_algebraicClosure_finiteField (F := F) (p := p)
  have hc : Fintype.card (ZMod p) = p := ZMod.card p
  obtain ⟨a, ha⟩ := BaseFieldPreimage.exists_of_pow_card (ZMod.castHom (dvd_refl p) (AlgebraicClosure F))
    v (by rw [hc]; exact hv)
  exact ⟨a, by rw [ZMod.natCast_val]; exact ha⟩

end ArtinSchreierTelescoping
end G
end PadicSections
