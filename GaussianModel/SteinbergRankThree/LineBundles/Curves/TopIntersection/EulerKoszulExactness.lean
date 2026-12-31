import GaussianModel.SteinbergRankThree.LineBundles.Curves.RegularModules.Basic

noncomputable section
namespace SteinbergRankThree.Bundles.Curves.RegularModule
open CategoryTheory Finset NefGradedModule
universe u
variable {M : Weights} {R : Type u} [Ring R] {P : NefGradedModule M R} {n : ℕ} {w w' : Finset (Fin n) → M.nef} {s : Fin n → M.S}

theorem Fits.add (h : Fits w s) (c) : Fits (w · + c) s := fun m => by simpa using h m

variable [Length R]

end SteinbergRankThree.Bundles.Curves.RegularModule
