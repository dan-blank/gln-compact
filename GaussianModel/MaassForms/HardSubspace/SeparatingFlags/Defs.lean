import GaussianModel.MaassForms.HardSubspace.Scales.Defs
import GaussianModel.MaassForms.HardSubspace.Conditioning.BiasFlagCovariance
import GaussianModel.MaassForms.AdicConstants.LargeMatrices.AllNumberFields
import GaussianModel.MaassForms.AdicConstants.OneNumberField.Main
import GaussianModel.MaassForms.AdicConstants.Completion.Defs
import GaussianModel.Foundations.Motives.NumberFields.Main

namespace Maass.HardSubspace₂.SeparatingFlags₂
open GaussianFoundations Filter
variable {L : Lin} [Ranked L] {ι : Type} [Finite ι]

def Lowers (g : Mat ι ι) (y : GaussianFoundations.Flag (L.Sub ι)) (w : ℝ) : Prop := ∀ t, ∀ v ∈ y t, g.app v ∈ y (t - w)

structure Tests where
  (n J : ℕ)
  pos : 0 < n
  g : Fin J → Mat (Bits n) (Bits n)

structure Tests.Fits (r : Tests) (c b ε : ℝ) (y : GaussianFoundations.Flag (L.Sub (Bits r.n))) : Prop where
  lawSupportedInIcc₂ : y.LawSupportedIn (Set.Icc (-b) b)
  norm : c ^ 2 * r.n * 2 ^ r.n ≤ ‖y‖ ^ 2
  mean : -ε ≤ y.mean
  semistable (Y : L.Sub Unit) : y.meanOn (Y.pow _) ≤ ε
  lowers (t : Fin r.J) : Lowers (r.g t) y (Real.log (2 * (t.1 + 1)))

class Lists : Prop where
  out : ∃ c > (0 : ℝ), ∃ (C : ℝ) (b : Tests → ℝ), ∀ (K : Type) [Field K] [NumberField K] (R : Finset Tests) (n : ℕ), ∀ ε > (0 : ℝ),
    ExistsAdmissibleModel K fun L _ => Nonempty (NearCube (Neutral : Class L) n C ε) ∧
      ∀ r ∈ R, ∃ y : GaussianFoundations.Flag (L.Sub (Bits r.n)), (∀ t, Neutral (y t)) ∧ r.Fits c (b r) ε y

end Maass.HardSubspace₂.SeparatingFlags₂
