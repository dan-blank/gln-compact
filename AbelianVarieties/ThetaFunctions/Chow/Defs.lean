import AbelianVarieties.ThetaFunctions.Chow.Cone

namespace AnalyticThetaSeries.K

open MvPolynomial

abbrev Rel (A ι : Type) [CommRing A] : Type 1 :=
  ∀ (Ω : Type) [Field Ω], (A →+* Ω) → (ι → Ω) → Prop

variable {A A' ι κ : Type} [CommRing A] [CommRing A'] {P Q : Rel A ι}

end AnalyticThetaSeries.K
