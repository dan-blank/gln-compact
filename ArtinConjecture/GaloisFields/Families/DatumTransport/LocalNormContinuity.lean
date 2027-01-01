import Reciprocity.RegularWeight.PadicGroups.LocalLanglands.Statement
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
namespace ArtinGaloisProofs.rks_nu

section core
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]

theorem valued_le_one_iff_norm_le_one (v : HeightOneSpectrum (𝓞 F)) (x : v.adicCompletion F) : Valued.v x ≤ 1 ↔ ‖x‖ ≤ 1 := by
  rw [FinitePlace.norm_def, ← NNReal.coe_one, NNReal.coe_le_coe,
    ← (WithZeroMulInt.toNNReal_strictMono (HeightOneSpectrum.one_lt_absNorm_nnreal v)).le_iff_le, map_one]

variable {v : RamanujanSelberg.Pl F} {w : RamanujanSelberg.Pl K}

end core

section bound
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] {v : RamanujanSelberg.Pl F} {w : RamanujanSelberg.Pl K}

theorem mem_int_iff (v : RamanujanSelberg.Pl F) (x : v.adicCompletion F) : x ∈ v.adicCompletionIntegers F ↔ ‖x‖ ≤ 1 := by
  rw [HeightOneSpectrum.mem_adicCompletionIntegers, valued_le_one_iff_norm_le_one]

end bound
end ArtinGaloisProofs.rks_nu
