import AutomorphicForms.GeneralLinear.ArchimedeanParameters.CMComparison

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical Topology

namespace GeneralLinearForms.Proofs₂.CharacterQuadraticExtension
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ArchimedeanParameters

theorem q2 {k : Type} [Field k] [NumberField k] (v : Pl k) : 2 ≤ q v := by
  unfold q
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := fun h => v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 h)
  have : 2 ≤ Ideal.absNorm v.asIdeal := by omega
  exact_mod_cast this

end GeneralLinearForms.Proofs₂.CharacterQuadraticExtension
