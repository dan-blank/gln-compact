import AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCocycles.FactorFibres
noncomputable section
namespace PadicSections
namespace G
namespace OuterAction₂
open Kal Matrix
def tM {k : Type} [Field k] {m : ℕ} {n : Fin m → Type} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] (ε : Fin m → Bool) (A : ∀ i, Matrix (n i) (n i) k) :
    Matrix (∀ i, n i) (∀ i, n i) k := fun x y => ∏ i, (if ε i then A i else (A i)⁻¹ᵀ) (x i) (y i)
end OuterAction₂
end G
end PadicSections
