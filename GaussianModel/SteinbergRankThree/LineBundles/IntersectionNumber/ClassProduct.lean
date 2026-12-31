import GaussianModel.SteinbergRankThree.LineBundles.IntersectionNumber.FierzIdentity

noncomputable section

namespace SteinbergRankThree.Bundles.Number

open Finset Function

variable {V Λ T : Type*} [AddCommGroup Λ] [AddCommGroup T]

structure Form (wt : T →+ Λ) where
  map : T →+ Λ →+ Λ →+ Λ →+ Λ →+ ℝ
  swap₀ (δ ε x y z) : map δ (wt ε) x y z = map ε (wt δ) x y z
  swap₁ (δ w x y z) : map δ w x y z = map δ x w y z
  swap₂ (δ w x y z) : map δ w x y z = map δ w y x z
  swap₃ (δ w x y z) : map δ w x y z = map δ w x z y

def det (d : Fin 2 → V → V → ℤ) (u v w : V) : ℝ := d 0 u v * d 1 u w - d 1 u v * d 0 u w

variable [Fintype V]

namespace Form

variable {wt : T →+ Λ} (B : Form wt) (q : V → T)

def weight (J : Fin 5 → V) : ℝ := B.map (q (J 0)) (wt (q (J 1))) (wt (q (J 2))) (wt (q (J 3))) (wt (q (J 4)))

variable {B q}

variable {d : Fin 3 → Fin 2 → V → V → ℤ} {P : Fin 2 → Fin 2 → Λ} {f f' : V → V → V → ℝ}

end Form

end SteinbergRankThree.Bundles.Number
