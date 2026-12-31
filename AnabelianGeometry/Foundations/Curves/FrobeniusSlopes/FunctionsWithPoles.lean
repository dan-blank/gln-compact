import AnabelianGeometry.Foundations.Curves.FrobeniusSlopes.OrderBound

noncomputable section
open scoped Classical
namespace PadicSections
namespace G
namespace FrobeniusSlopes
open PowerSeries

structure FunctionsWithPolesData (O K A Z B : Type) [CommRing O] [Field K] [CommRing A] [Algebra O A] [CommRing B] [Algebra O B] where
  (N : ℕ) (ι : A →ₐ[O] B) (F : B →ₐ[O] B) (ev : Z → (B →ₗ[O] O)) (rg : Z → Subalgebra O B) (lv : B → ℕ → Prop) (ps : Z → B) (al be : Z → K) (Q : Polynomial K)
end FrobeniusSlopes
end G
end PadicSections
