import GaussianModel.SteinbergRankThree.Descent.RuledSurface.Heights.Poles
import GaussianModel.RankTwo.BaseChange.Slopes.Gauge

namespace SteinbergRankThree.Hodge.Variety
open GaussianFoundations GaussianFoundations.Galois Maass Hulls RankTwoForms.Slopes
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Variety Ω} {ξ : V.Cl} {A A' C K M S X : Ω.Sub Unit} {P : Sys Ω} {θ δ e y w ε Λ : ℝ} {R : Set Site}

variable (V) in
structure Completes (ξ : V.Cl) (M A A' : Ω.Sub Unit) : Prop where
  sheaf : V.Sheaf A'
  inf : M ⊓ A' = M ⊓ A
  sup : M ⊔ A' = ⊤
  height : ξ ⬝ V.poles A' ≤ ξ ⬝ V.chern (sys M A)

theorem Completes.rank (h : V.Completes ξ M A A') : 1 - rk A' = exc M A := by
  rw [← excess_self_inf₃, ← h.inf, excess_self_inf₃]; simp [exc, h.sup]

end SteinbergRankThree.Hodge.Variety
