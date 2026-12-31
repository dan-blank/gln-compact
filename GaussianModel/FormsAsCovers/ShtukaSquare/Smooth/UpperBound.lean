import GaussianModel.FormsAsCovers.ShtukaSquare.Smooth.DeepLevels
import GaussianModel.FormsAsCovers.ShtukaSquare.Smooth.TranslateMeans

noncomputable section
namespace FormsAsCovers.Blur.Image
open GaussianFoundations.Laurent QuaternionForms Filter
open Gens (all mul_subset)
open scoped ENNReal NNReal

variable {R 𝔾 ℒ J : Type} [OpField R] [Group 𝔾] [Preorder ℒ] [Fintype J] {𝒮 : ℝ × ℝ → AddSubgroup R} {D D₁ Dc E : ℝ × ℝ}

namespace Space₂
variable (N : Space₂ 𝒮) {𝔞 𝔟 𝔫 : Gens R} {X Z Z₁ Z₂ Z₃ : ℝ × ℝ → Submodule N.Λ N.Amb} {q : N.Amb →ₗ[N.Λ] N.Amb}

structure IsMap (q : N.Amb →ₗ[N.Λ] N.Amb) (E : ℝ × ℝ) : Prop where
  smul (s : R) (ξ : N.Amb) : q (s • ξ) = s • q ξ
  le (D : ℝ × ℝ) : (N.Γ (D - E)).map q ≤ N.Γ D

variable {N} in
theorem IsMap.ideal (h : N.IsMap q E) (X 𝔞 D) : N.ideal (fun D => (X (D - E)).map q) 𝔞 D = (N.ideal X 𝔞 (D - E)).map q := by
  simp only [Space₂.ideal, Submodule.map_iSup, ← Submodule.map_comp, sub_right_comm D E]
  refine iSup_congr fun p => iSup_congr fun _ => ?_; congr 1; ext; simp [h.smul]

theorem ideal_one (h : 𝔞 ⊆ all 𝒮) (m : (0, 1) ∈ 𝔞) : N.ideal N.Γ 𝔞 D = N.Γ D :=
  (N.isSub_Γ.ideal_le h).antisymm fun ξ k => by simpa using N.smul_mem_ideal (X := N.Γ) (D := D) (ξ := ξ) m (by simpa)

variable [LinearOrder J] {𝔪 : J → Gens R}

def _root_.FormsAsCovers.Blur.Image.Gens.after (𝔪 : J → Gens R) (j : J) : Gens R := ⋃ i > j, 𝔪 i

theorem sum_layers (𝔪 : J → Gens R) (W D) : ∑ j, N.G (N.ideal N.Γ (𝔪 j) D) (N.ideal N.Γ (.after 𝔪 j) D ⊔ W) = N.G (N.ideal N.Γ (⋃ j, 𝔪 j) D) W := by
  suffices ∀ s : Finset J, ∑ j ∈ s, N.G (N.ideal N.Γ (𝔪 j) D) (N.ideal N.Γ (⋃ i ∈ s, ⋃ _ : j < i, 𝔪 i) D ⊔ W) = N.G (N.ideal N.Γ (⋃ j ∈ s, 𝔪 j) D) W by
    simpa [Gens.after] using this .univ
  intro s
  induction s using Finset.induction_on_min with
  | empty => simp
  | insert a s l i =>
    rw [Finset.sum_insert fun m => (l a m).false, Finset.set_biUnion_insert a s 𝔪, Set.union_comm, N.ideal_union, N.G.sup_left, ← i, add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun j m => by simp [(l j m).not_gt]
    · congr 3; ext; simp; grind

theorem sum_excess (𝔪 : J → Gens R) (𝔫 D) : ∑ j, N.excess (𝔪 j) (.after 𝔪 j ∪ 𝔫) D = N.excess (⋃ j, 𝔪 j) 𝔫 D := by
  simpa only [excess, ideal_union] using N.sum_layers 𝔪 _ D

end Space₂

namespace Levels
variable {B : Space₂ 𝒮} (𝓛 : Levels 𝔾 ℒ B) (N : Space₂ 𝒮)

abbrev move (g : 𝔾) : Space₂ 𝒮 := N.twist _ (𝓛.respects (g, g)).mem

def General (Z : ℝ × ℝ → Submodule N.Λ N.Amb) (D₁ Dc D : ℝ × ℝ) (s : ℝ≥0∞) : Prop := ∀ ⦃J : Type⦄ [Fintype J] ⦃Gen Rel : J → Gens R⦄, (∀ j, Gen j ⊆ all 𝒮) →
  (∀ j, ∀ p ∈ Gen j, p.1 ∈ Set.Icc 0 D₁) → (∀ j, Rel j ⊆ all 𝒮) → ∀ ε > 0,
    InMean (fun g => ∑ j, N.image Z ((Gen j).map (𝓛.act (g, g))) ((Rel j).map (𝓛.act (g, g))) ((Gen j).map (𝓛.act (g, g))) D)
      (s * ∑ j, B.excess (Gen j) (Rel j) Dc + ε)

variable {𝓛 N} [IsDirectedOrder ℒ] [Nonempty ℒ] {𝔫 : ℒ → Gens R} {Gen Rel 𝒦 : J → ℒ → Gens R} {Z : ℝ × ℝ → Submodule N.Λ N.Amb} {m δ : ℝ≥0} {y : Bool} {s : ℝ≥0∞} {n ν : ℕ}

structure IsChain (𝓛 : Levels 𝔾 ℒ B) (𝔪 : J → Gens R) (D₀ : ℝ × ℝ) : Prop where
  isLocal (j : J) : 𝓛.IsLocal fun _ => 𝔪 j
  one : (0, 1) ∈ ⋃ j, 𝔪 j
  deg (j : J) : ∀ p ∈ 𝔪 j, p.1 ∈ Set.Icc 0 D₀

end Levels
end FormsAsCovers.Blur.Image
