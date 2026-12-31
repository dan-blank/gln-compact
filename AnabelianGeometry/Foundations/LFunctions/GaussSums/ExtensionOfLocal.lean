import Mathlib
import AnabelianGeometry.Foundations.LFunctions.GaussSums.ExtensionStatement

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem isHecke_inv_char {ka K : Type} [Field ka] [Field K] [Algebra ka K] {R : Type}
    [CommMonoid R] {M : Finset (B.HPlace ka K)} {ch : Ide ka K →* Rˣ} (hch : IsHecke M ch) :
    IsHecke M ch⁻¹ := by
  obtain ⟨⟨n, hn, hpow⟩, hc, hu⟩ := hch
  refine ⟨⟨n, hn, fun x => ?_⟩, fun x hx => ?_, fun x hx hM => ?_⟩
  · rw [MonoidHom.inv_apply, inv_pow, hpow, inv_one]
  · rw [MonoidHom.inv_apply, hc x hx, inv_one]
  · rw [MonoidHom.inv_apply, hu x hx hM, inv_one]

end FunctionFieldLFunctionRoots
end G
end PadicSections
