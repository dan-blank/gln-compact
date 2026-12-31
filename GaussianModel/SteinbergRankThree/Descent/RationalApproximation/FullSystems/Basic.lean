import GaussianModel.SteinbergRankThree.Descent.RationalApproximation.Defs
import GaussianModel.RankTwo.Descent.Sides.Volumes.FullSystems.Main

namespace SteinbergRankThree.Descent
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Varieties Filter Topology

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω (Fin 2)}
  {X Y Z V K : ∀ n, Sys (Ω n)} {a : Fin 2 → ℝ} {α β : 𝓕.Cl} {v σ Λ p s w : ℝ} {i : Fin 2}

theorem Full.congr (x : Full 𝓕 X) (e : ∀ᶠ n in 𝓕.𝒰, X n = Y n) : Full 𝓕 Y :=
  have y := x.rational.congr e
  ⟨y, cls_congr e ▸ x.pos, fun l => by rw [← cls_congr e, ← x.hull l, ← hullOver_univ y.over l, ← hullOver_congr e, hullOver_univ x.rational.over l]⟩

end SteinbergRankThree.Descent
