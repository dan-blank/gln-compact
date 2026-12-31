import GaussianModel.FormsAsCovers.MainTheorem.Model.TotalSpace.ShtukaField
import GaussianModel.AllRanks.Values.Rank.Main

namespace FormsAsCovers.Summit.Total
open GaussianFoundations Filter Grand FormsAsCovers.Graph FormsAsCovers.Powers FormsAsCovers.Period FormsAsCovers.Cover.Model NumberField
open scoped Grand.Volume

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n]

theorem exists_setting (rank : 2 ≤ frank n) (m) {S : Finset (FarHeightComposite L n)} (uses : ∀ s ∈ S, s.UsesOnly m) :
    ∃ 𝓖 : Grand.Setting L n, S ⊆ 𝓖.sights ∧ 𝓖.SeesLegs ∧ ∀ s ∈ 𝓖.sights, s.UsesOnly m := by
  classical
  obtain ⟨H, small⟩ := Growth.exists_isSmall L n
  obtain ⟨𝓖, k, sub, -⟩ := Setting.exists_usesOnly rank m (S := insert (.second H) (insert (.first m H) S))
    (by simp only [Finset.forall_mem_insert]; exact ⟨.second H, .first H, uses⟩) Set.countable_empty
  simp only [Finset.insert_subset_iff] at sub
  exact ⟨𝓖, sub.2.2, ⟨H, m, small, sub.1, sub.2.1⟩, k⟩

theorem exists_core [Subsingleton (InfinitePlace (Fld n))] (rank : 2 ≤ frank n) {𝓖 : Grand.Setting L n} {m} (uses : ∀ s ∈ 𝓖.sights, s.UsesOnly m) (𝓗 S) (G : Ground L n) :
    ∃ T : Core 𝓖 𝓗 S, T.ground = G := ⟨⟨rank, ⟨m, uses⟩, G, Classical.ofNonempty⟩, rfl⟩

end FormsAsCovers.Summit.Total
