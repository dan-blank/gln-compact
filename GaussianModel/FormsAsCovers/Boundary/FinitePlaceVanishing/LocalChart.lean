import GaussianModel.FormsAsCovers.Boundary.FinitePlaceVanishing.DualBasis
import GaussianModel.FormsAsCovers.Boundary.Basic
import GaussianModel.FormsAsCovers.Boundary.WhittakerInduction.Defs
import GaussianModel.FormsAsCovers.Boundary.WhittakerInduction.RadonMeasures
import GaussianModel.FormsAsCovers.Boundary.FormalSheaves.Main

noncomputable section
namespace FormsAsCovers.Boundary.FinitePlaceVanishing
open Grand Grand.𝔸 Grand.Chain Grand.Limit Set Filter Topology Half NumberField FormsAsCovers.Tests FormsAsCovers.Tests.Global
open FormsAsCovers.Tube hiding fibre
open scoped Matrix Matrix.Norms.Operator
variable {n M N : ℕ} {P : Type} {S : Support P n} {u v e g : P → ℝ} {𝓕 𝓖 : Filter P}

variable [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] {U : Set (GL (Fin n) ℝ)} {h x y : Global.Frame n} {φ : Test (Fin n) ℝ} {i : Fin (frank n)}

@[fun_prop] theorem continuous_dual : Continuous fun y : Global.Frame n => dual y i :=
  (Units.continuous_coe_inv.comp continuous_turn).matrix_mulVec continuous_const

variable [Divisors P] {π : Patch (allPlaces P) (frank n) (Flat.Label n)} {τ : P → ℝ → ℝ} {δ ε w : ℝ}

end FormsAsCovers.Boundary.FinitePlaceVanishing
