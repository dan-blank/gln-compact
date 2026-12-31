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
def pe (z : Z) : ℕ := Function.minimalPeriod M.fr z
def A (a : Z) : Subalgebra O B := ⨅ z : {z // z ≠ a}, M.rg z
def tau (n : ℕ) (T : Set Z) (L : ℕ) (h : B) : K := ∑ᶠ (z : Z) (_ : z ∉ T ∧ 0 < L ∧ M.pe z ∣ n * L), algebraMap O K ((M.al z ^ (n * L / M.pe z) + M.be z ^ (n * L / M.pe z)) * M.ev z h)
end TwistedRootModel
end FrobeniusSlopes
end G
end PadicSections
