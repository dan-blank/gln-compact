import GaussianModel.FormsAsCovers.MainTheorem.Robustness.SubquotientRanks

noncomputable section
namespace FormsAsCovers.Summit.Robustness
open QuaternionForms RamanujanBound Filter Topology Finset
open scoped ENNReal

section
variable {ι : Type} (𝒰 : Ultrafilter ι) {R V : ι → Type} [∀ i, Ring (R i)] [∀ i, BigLength (R i)] [∀ i, Gauged (R i)] [∀ i, AddCommGroup (V i)] [∀ i, Module (R i) (V i)]
  (X₀ X₁ X : ∀ i, Submodule (R i) (V i)) {Y₀ Y₁ Y : ∀ i, Submodule (R i) (V i)}

structure Between : Prop where
  low : gap 𝒰 X₀ X = 0
  high : gap 𝒰 X X₁ = 0

variable {𝒰 X₀ X₁ X}

theorem gap_le_of_null (x : gap 𝒰 X X₁ = 0) (y : gap 𝒰 Y₀ Y = 0) : gap 𝒰 X Y ≤ gap 𝒰 X₁ Y₀ :=
  (gap_triangle X X₁ Y).trans (by simpa [x, y] using gap_triangle (𝒰 := 𝒰) X₁ Y₀ Y)

theorem Between.mem (h : Between 𝒰 X₀ X₁ X) (k : Between 𝒰 Y₀ Y₁ Y) (fin : gap 𝒰 X₁ Y₀ ≠ ∞) :
    gap 𝒰 X Y ≠ ∞ ∧ (gap 𝒰 X Y).toReal ∈ Set.Icc (gap 𝒰 X₀ Y₁).toReal (gap 𝒰 X₁ Y₀).toReal :=
  have l := gap_le_of_null h.2 k.1
  have top := ne_top_of_le_ne_top fin l
  ⟨top, ENNReal.toReal_mono top (gap_le_of_null h.1 k.2), ENNReal.toReal_mono fin l⟩
end

end FormsAsCovers.Summit.Robustness
