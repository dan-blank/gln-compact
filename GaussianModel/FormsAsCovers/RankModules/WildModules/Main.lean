import GaussianModel.FormsAsCovers.RankModules.WildModules.TestComparison
import GaussianModel.FormsAsCovers.RankModules.RationalFiltrations.Limit
import GaussianModel.FormsAsCovers.RankModules.RationalFiltrations.BoundedDepth
import GaussianModel.FormsAsCovers.RankModules.GradingPerturbation

noncomputable section
namespace FormsAsCovers.Labels
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples Lin.Sub
open GaussianFoundations.Galois (SitedFieldEmbedding)
open GaussianFoundations.Nullstellensatz (SeparablyClosed)

namespace Kron
variable {k N L : Lin} [Tensor k] [Complete k] [Products k] [Sited N] [Tensor L] [Complete L] [Products L] {ι : Type} {M : Kron k ι} {S : Set Site}
  {d : Op k} {C γ η α : ℝ}

theorem tilt_inf_spectator (j : SitedFieldEmbedding k L) {X Z : L.Sub Unit} (l : M.sites ⊆ S) (x : On S X) (z : On Sᶜ Z) : M.tilt j (X ⊓ Z) = M.tilt j X * rk Z := by
  have e {a} (m : a ∈ own M.toMod) : rk (img (up j a) (X ⊓ Z)) = rk (img (up j a) X) * rk Z := by
    have l := (up j).lies_iff.2 (Lies.mono m.2 l)
    have := Op.lies_iff.1 l
    rw [Stable.img_inf l x z, Indep.rk_inf ⟨S, by unfold img; in_class, z⟩]
  rw [tilt, tilt, e M.p_mem, e M.q_mem]; ring

end Kron

end FormsAsCovers.Labels
