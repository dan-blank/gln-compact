import GaussianModel.SteinbergRankThree.Frobenius.Lattices.GaussPointInvariants
import GaussianModel.RankTwo.Foundations.ValuedFields.ArtinReesKrull

namespace SteinbergRankThree.Frobenius.Valuation
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField
noncomputable section

variable [Datum] {Z : Flow} {K : Lin} [Tensor K] [Complete K] {W : Weil Z} {σ : Action Z K} {𝓕 : Functions W σ} {𝒞 : 𝓕.Classes} {x : Prime W}
  (η : Valuation 𝒞 x) {ι : Type} [Finite ι] {s : x.unif.group} (a : s.1 0 1 = 0) (b : s.1 0 2 = 0) (A : 𝓕.Fn.Sub ι) {Y Y' : η.L.Mod ι} {t u : ℝ}

@[simp] theorem modAt_ball (g t) : η.modAt g (ball t : η.L.Mod ι) = ball (x.unif.scale g * t) := by
  have := η.modAt_lat g (⊤ : K.Sub ι)
  simp only [Lax.map_top, lat_top] at this
  simpa [this] using η.modAt_twist g (ball 0 : η.L.Mod ι) t

include a b

end
end SteinbergRankThree.Frobenius.Valuation
