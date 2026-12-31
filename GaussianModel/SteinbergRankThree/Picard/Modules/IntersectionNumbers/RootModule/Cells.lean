import GaussianModel.SteinbergRankThree.Surface.FatPointVanishing
import GaussianModel.SteinbergRankThree.Surface.Variety.Defs

namespace SteinbergRankThree.Picard.Modules.Lower

open GaussianFoundations Maass Divisor Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {β β' ψ φ E : Profile G} {u : ℝ} {V : Set G}

theorem tendsto_star : Tendsto Divisor.star (thin G) (thin G) := Level.thin_bot (G := G) ▸ (⊥ : Level G).tendsto_star

theorem exists_pos {p : Profile G → Prop} (h : ∀ᶠ E in thin G, p E) : ∃ E, p E ∧ 0 < E 1 := by
  obtain ⟨χ, h, -, -, -, -, o, -⟩ := (⊥ : Level G).exists_flat_mem (Level.thin_bot (G := G) ▸ h) univ_mem one_pos
  obtain ⟨η, h, e⟩ := (h.and self_mem_nhdsWithin).exists
  exact ⟨_, h, by simpa [o.self_of_nhdsSet 1 (one_mem _)] using e⟩

end SteinbergRankThree.Picard.Modules.Lower
