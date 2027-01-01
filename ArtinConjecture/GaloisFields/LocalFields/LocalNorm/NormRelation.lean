import Mathlib
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
namespace ArtinGaloisProofs.LocalNormPrimesOver

section Val
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

theorem vle (x y : v.adicCompletion F) : Valued.v x ≤ Valued.v y ↔ ‖x‖ ≤ ‖y‖ := by
  rw [FinitePlace.norm_def, FinitePlace.norm_def, NNReal.coe_le_coe]
  exact ((WithZeroMulInt.toNNReal_strictMono (HeightOneSpectrum.one_lt_absNorm_nnreal v)).le_iff_le).symm

end Val

end ArtinGaloisProofs.LocalNormPrimesOver
