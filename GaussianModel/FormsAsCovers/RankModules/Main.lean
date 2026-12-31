import GaussianModel.FormsAsCovers.RankModules.WildModules.Main
import GaussianModel.FormsAsCovers.RankModules.WildModules.LimitField.Defs
import GaussianModel.FormsAsCovers.RankModules.Galois.Descent

noncomputable section
namespace FormsAsCovers.Labels
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples Lin.Sub
open GaussianFoundations.Galois (SitedFieldEmbedding)
open GaussianFoundations.Nullstellensatz (SeparablyClosed)
open Filter Topology
open GaussianFoundations.Galois (Action)

section
variable {k Ω N : Lin} [Tensor k] [Complete k] [Products k] [Tensor Ω] [Complete Ω] [Products Ω] [Sited N] {G : Type} [Group G] [TopologicalSpace G]
  {ι : Type} {ρ : Action G Ω} {j : SitedFieldEmbedding k Ω} {i : SitedFieldEmbedding Ω N} {Δ : Set G} {X Y : Ω.Sub Unit}

def IsMean (ρ : Action G Ω) (Δ : Set G) (S : Set Site) (Y X : Ω.Sub Unit) : Prop :=
  ∃ (T : Set Site) (s : ℕ → Finset G) (e : ℕ → G → Op Ω), S ⊆ T ∧ On T Y ∧ (∀ n, ↑(s n) ⊆ Δ ∧ IsWeights T (s n) (e n)) ∧
    Tendsto (fun n => mean (s n) (e n) (ρ · Y)) atTop (𝓝 X)

theorem Kron.isWild_emb {M : Kron Ω ι} : M.IsWild i (i Y) ↔
    ∃ T : Set Site, T.Countable ∧ Disjoint (M.sites ∪ M.spare) T ∧ On (M.sites ∪ T) Y ∧ ∀ a ∈ off M.ring T, Keeps a Y := by
  simp [IsWild, Keeps, img_map]

end

end FormsAsCovers.Labels
