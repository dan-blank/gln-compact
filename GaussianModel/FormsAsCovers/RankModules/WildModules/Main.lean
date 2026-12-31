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

theorem HasStableTests.isGain {j : SitedFieldEmbedding k N} {t P} (h : M.HasStableTests j d t γ η α) (w : M.IsWild j P) (sub : M.sites ∪ M.spare ⊆ S) (o : On S P) (acts : Acts j) :
    IsGain S fun Z Z' => M.growth j (P ⊓ Z) - M.growth j (P ⊓ Z') - t (P ⊓ Z) (P ⊓ Z') := by
  have v {Z} (z : On Sᶜ Z) := w.inf (.value acts (On.mono z (Set.compl_subset_compl.2 sub)))
  refine ⟨⟨4 + γ, fun {Z Z'} z z' l => ?_⟩, fun x y z l m => by linarith [h.add (v x) (v y) (v z) (inf_le_inf_left _ l) (inf_le_inf_left _ m)]⟩
  have e a : 0 ≤ rk (img a (P ⊓ Z')) - rk (img a (P ⊓ Z)) ∧ rk (img a (P ⊓ Z')) - rk (img a (P ⊓ Z)) ≤ rk Z' - rk Z := by
    rw [← excess_of_ge₂ l, ← excess_of_ge₂ (img_mono (inf_le_inf_left _ l))]
    exact ⟨exc_nonneg .., by grw [Stable.exc_img_img_le, excess_inf_inf, excess_self₃, zero_add]⟩
  obtain ⟨p, p'⟩ := e (M.p.map j.toHom); obtain ⟨q, q'⟩ := e (M.q.map j.toHom)
  obtain ⟨r, r'⟩ := abs_le.1 (h.bound w ⟨l, S, sub, o, z, z'⟩)
  rw [abs_le, growth, growth]; constructor <;> linarith [mul_nonneg M.l_mem.1 p, mul_le_mul_of_nonneg_right M.l_mem.2 p]

end Kron

end FormsAsCovers.Labels
