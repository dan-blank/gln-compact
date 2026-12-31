import AnabelianGeometry.Foundations.Curves.FrobeniusSlopes.FunctionsWithPoles

noncomputable section
open scoped Classical
namespace PadicSections
namespace G
namespace FrobeniusSlopes
open PowerSeries

structure TwistedRootModel (O Z B : Type) [CommRing O] [CommRing B] [Algebra O B] where
  (π : O) (p f N n : ℕ) (G : ℕ → Submodule O B) (F : B →ₐ[O] B) (t : B) (fr : Z ≃ Z) (ev : Z → (B →ₗ[O] O)) (rg : Z → Subalgebra O B) (ea eb : Fin n → B) (ps : Z → B) (al be : Z → O)
namespace TwistedRootModel
variable {O Z B : Type} (K : Type) [CommRing O] [Field K] [Algebra O K] [CommRing B] [Algebra O B] (M : TwistedRootModel O Z B)
def A (a : Z) : Subalgebra O B := ⨅ z : {z // z ≠ a}, M.rg z
end TwistedRootModel
end FrobeniusSlopes
end G
end PadicSections
