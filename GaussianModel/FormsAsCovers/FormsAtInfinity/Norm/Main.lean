import GaussianModel.FormsAsCovers.FormsAtInfinity.Norm.GreenForms

noncomputable section

namespace FormsAsCovers.Infinity.Norm.Atlas

open Tests Filter Topology Setup
open MvPolynomial (X)

variable {P J J' : Type} {Y : Space P} {n m : ℕ} {F : Setup Y} (A : Atlas n F.toFibre) (L : Line F) {Z W : P → ℝ}

abbrev degree (G : J → List (Term F m)) (T : Sheaves P) := series T fun j => poly L.g (G j)

variable {A L} {G : J → List (Term F (m + 1))} {G' : J' → List (Term F (m + 1))} {c : J → ℝ} {c' : J' → ℝ}

end FormsAsCovers.Infinity.Norm.Atlas
