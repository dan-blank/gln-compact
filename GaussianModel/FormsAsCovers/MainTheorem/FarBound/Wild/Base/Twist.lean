import GaussianModel.FormsAsCovers.MainTheorem.FarBound.Tiles.BoxSpans

noncomputable section

namespace FormsAsCovers.Summit.Far.Tiles

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Submodule

variable {K F : Type} [OpField K] [OpField F] [Consts K F] {a η : F}

theorem isUnit_of_central (c : ∀ b, Commute a b) (ne : a ≠ 0) : IsUnit a := by
  obtain ⟨n, l⟩ := Archimedean.arch 1 (norm_pos_iff.2 ne)
  obtain ⟨x, y, e⟩ := exists_compression (x := a) (n := n) (by simpa using l)
  simp only [← (c _).eq, mul_assoc, ← Finset.mul_sum] at e
  exact ⟨⟨_, _, e, (c _).eq ▸ e⟩, rfl⟩

namespace Grid
variable (Γ : Grid K F) {t s t' s' : ℕ}

theorem of_le (m : a ∈ Γ.sec t s) (p : t ≤ t' := by omega) (q : s ≤ s' := by omega) : a ∈ Γ.sec t' s' := by simpa [p, q] using Γ.mul m (Γ.one (t' - t) (s' - s))

variable {Γ} (inv : η * (Γ.ξ - 1) = 1)
include inv

end Grid

end FormsAsCovers.Summit.Far.Tiles
