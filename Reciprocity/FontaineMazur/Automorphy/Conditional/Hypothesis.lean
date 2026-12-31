import Functoriality.SmallRank.Statements.CuspForms.Statement

open NumberField IsDedekindDomain Filter

namespace FontaineMazurTheory.Automorphy

variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω]

noncomputable def inducedAt (Z : HeightOneSpectrum (𝓞 F) → Multiset ℂ) (v : HeightOneSpectrum (𝓞 ℚ)) : Multiset ℂ :=
  ∑ᶠ w ∈ {w : HeightOneSpectrum (𝓞 F) | w.under (𝓞 ℚ) = v}, (Z w).bind (Polynomial.nthRoots (w.asIdeal.inertiaDeg ℤ))

end FontaineMazurTheory.Automorphy
