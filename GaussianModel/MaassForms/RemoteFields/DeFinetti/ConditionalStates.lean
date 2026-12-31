import GaussianModel.MaassForms.RemoteFields.DeFinetti.FlatPoints
import GaussianModel.MaassForms.RemoteFields.DeFinetti.Marginals
import GaussianModel.Foundations.Nullstellensatz.DeFinetti.Limit

noncomputable section
namespace Maass.Remote.DeFinettiTheory
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz GaussianFoundations.Nullstellensatz.DeFinettiTheory Equiv GaussianFoundations.Flag Finset Filter Topology

variable {K L : Lin} [Tensor K] [Tensor L] {e : SitedFieldEmbedding K L} {P : Spins} {b c q θ : ℝ} {m k r : ℕ} {σ : Finset ℕ → RankOneConstantFlag L} {Z : L.Sub Unit}

def test {S : Shape} (r : ℕ) (Z : L.Sub Unit) (M : Model S L) : ℝ := (M.y (some r)).meanOn (M.i Z)

theorem rising_test {S : Shape} (r) (Z : L.Sub Unit) : Rising (test (S := S) r Z) := by
  convert Rising.pair (P := S) (.var (some r)) (.const (ind Z) ⟨_, _, Shadow.lawSupportedIn_ind Z⟩); simp [test, img, map_ind]

variable (e) in
structure IsMean {S : Shape} (q : ℝ) (E : (Model S L → ℝ) →ₗ[ℝ] ℝ) : Prop where
  flat (f) : (∀ M, Over e M → f M = 0) → E f = 0
  mono : Monotone E
  one : E 1 ∈ Set.Icc 1 q
  mean (o) : E (fun M => (M.y o).mean) = 1

variable [Complete K] [Complete L] (rK : Rich K) (rL : Rich L) (c0 : 0 < c) (J : ℕ) (oZ : On (P.sites (Set.Ici r))ᶜ Z)
include rK rL oZ

end Maass.Remote.DeFinettiTheory
