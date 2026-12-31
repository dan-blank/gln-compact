import Reciprocity.FontaineMazur.Comparison.Ramification.Inertia

open NumberField AlgEquiv IsDedekindDomain

namespace FontaineMazurTheory.Checks.ArtinExamples

section

variable {K L : Type*} [Field K] [NumberField K] [Field L] [Algebra K L]

variable (L) in
theorem exists_above (v : HeightOneSpectrum (𝓞 K)) :
    ∃ 𝔓 : Ideal (𝓞 L), 𝔓.IsMaximal ∧ 𝔓.LiesOver v.asIdeal :=
  Ideal.exists_maximal_ideal_liesOver_of_isIntegral v.asIdeal

end

end FontaineMazurTheory.Checks.ArtinExamples
