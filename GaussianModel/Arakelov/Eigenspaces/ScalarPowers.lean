import GaussianModel.Arakelov.Eigenspaces.RationalSubspaces

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Eigen
open GaussianCohomology Matrix Filter Topology GaussianVarieties Setting Ground
open RankTwoForms.Planes (Adm)
open Arakelov.Transfer (Ruler letter Letter)
variable [Ground] [Plain] {J Λ ν α : Type} [Fintype J] [Fintype Λ] [DecidableEq Λ] [Fintype ν] [DecidableEq ν] {S : Set GaussianFoundations.Site} {ε : ℝ} {U : Ruler} {𝔖 : Scene J Λ U}
  (𝒟 : 𝔖.Descent ν S) {K n w : ℕ}

seal Scene.act

end Arakelov.Eigen
