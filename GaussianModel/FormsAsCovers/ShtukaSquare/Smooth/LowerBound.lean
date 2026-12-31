import GaussianModel.FormsAsCovers.ShtukaSquare.Smooth.UpperBound

noncomputable section
namespace FormsAsCovers.Blur.Image
open GaussianFoundations.Laurent QuaternionForms Filter
open Gens (all mul_subset)
open scoped ENNReal NNReal

variable {R 𝔾 ℒ : Type} [OpField R] [Group 𝔾] [Preorder ℒ] {𝒮 : ℝ × ℝ → AddSubgroup R} {D D' Dc E F F' : ℝ × ℝ} {m : ℝ≥0}

namespace Space₂
variable (N : Space₂ 𝒮) {B : Space₂ 𝒮} {𝔞 𝔞' 𝔟 𝔟' 𝔫 : Gens R} {X Z : ℝ × ℝ → Submodule N.Λ N.Amb} {σ : R} {P : N.Amb →ₗ[N.Λ] N.Amb}

def colen (Z : ℝ × ℝ → Submodule N.Λ N.Amb) (𝔫 : Gens R) (D : ℝ × ℝ) : ℝ≥0∞ := N.G (N.Γ D) (N.ideal N.Γ 𝔫 D ⊔ Z D)

@[simp] theorem colen_bot : N.colen ⊥ 𝔫 D = N.G (N.Γ D) (N.ideal N.Γ 𝔫 D) := by simp [colen]

def Multiple (B : Space₂ 𝒮) (m : ℝ≥0) : Prop := ∀ 𝔞 ⊆ all 𝒮, ∀ 𝔟 ⊆ all 𝒮, ∀ D, N.excess 𝔞 𝔟 D = m * B.excess 𝔞 𝔟 D

structure Injects (𝔫 : Gens R) (E : ℝ × ℝ) (σ : R) : Prop where
  mem : σ ∈ 𝒮 E
  mul : ∀ p ∈ 𝔫, (E + p.1, σ * p.2) ∈ 𝔫
  len (D : ℝ × ℝ) : N.excess {(E, σ)} 𝔫 (E + D) = N.excess {(0, 1)} 𝔫 D

@[gcongr] theorem excess_mono (h : 𝔞 ⊆ 𝔞') (k : 𝔟' ⊆ 𝔟) : N.excess 𝔞 𝔟 D ≤ N.excess 𝔞' 𝔟' D := N.G.mono (N.ideal_mono h) (N.ideal_mono k)

theorem excess_union (𝔞 𝔞' 𝔟 D) : N.excess (𝔞 ∪ 𝔞') 𝔟 D = N.excess 𝔞 𝔟 D + N.excess 𝔞' (𝔞 ∪ 𝔟) D := by simp only [excess, ideal_union, N.G.sup_left]

theorem excess_le_add (𝔞 𝔠 𝔟 D) : N.excess 𝔞 𝔟 D ≤ N.excess 𝔠 𝔟 D + N.excess 𝔞 (𝔠 ∪ 𝔟) D := (N.excess_mono Set.subset_union_right subset_rfl).trans (N.excess_union ..).le

theorem ideal_singleton (X p D) : N.ideal X {p} D = (X (D - p.1)).map (DistribSMul.toLinearMap N.Λ N.Amb p.2) := iSup_singleton

@[simp] theorem ideal_unit (X D) : N.ideal X {(0, 1)} D = X D := by ext; simp [ideal_singleton]

variable {N}

theorem Injects.map (h : N.Injects 𝔫 E σ) {A} (l : A ≤ N.Γ D) :
    N.G (A.map (DistribSMul.toLinearMap N.Λ N.Amb σ)) (N.ideal N.Γ 𝔫 (E + D)) = N.G A (N.ideal N.Γ 𝔫 D) := by
  have e := N.G.map_add_comap (DistribSMul.toLinearMap N.Λ N.Amb σ) (Y := N.ideal N.Γ 𝔫 D) (Y' := N.ideal N.Γ 𝔫 (E + D))
    (N.ideal_le_iff.2 fun p k ξ x => by simpa [mul_smul] using N.smul_mem_ideal (X := N.Γ) (D := E + D) (ξ := ξ) (h.mul p k) (by simpa))
  have z := h.len D
  rw [excess, excess, ideal_unit, ideal_singleton, add_sub_cancel_left] at z
  replace z := (ENNReal.add_right_inj (N.len_ne_top le_rfl)).1 ((z ▸ e (N.Γ D)).trans (add_zero _).symm)
  rw [← e A, nonpos_iff_eq_zero.1 ((N.G.mono_left (inf_le_inf_right _ l)).trans z.le), add_zero]

def _root_.FormsAsCovers.Blur.Image.Gens.of {ι : Type} (F : ℝ × ℝ) (s : ι → R) : Gens R := .range fun i => (F, s i)

variable {ι : Type} {s b : ι → R}

variable (N) in
theorem ideal_of (X F) (s : ι → R) (D) : N.ideal X (.of F s) (F + D) = ⨆ i, (X D).map (DistribSMul.toLinearMap N.Λ N.Amb (s i)) := by
  simp only [ideal, Gens.of, iSup_range, add_sub_cancel_left]

end Space₂

namespace Levels
variable {B N : Space₂ 𝒮} {𝓛 : Levels 𝔾 ℒ B} {𝔫 : ℒ → Gens R} {Z : ℝ × ℝ → Submodule N.Λ N.Amb} {P : N.Amb →ₗ[N.Λ] N.Amb} {l l' : ℒ} {δ ε : ℝ≥0∞} {y : Bool}

variable (𝓛) in
structure IsCoker (N : Space₂ 𝒮) (Z : ℝ × ℝ → Submodule N.Λ N.Amb) (E : ℝ × ℝ) (m : ℝ≥0) : Prop extends 𝓛.IsFree true N Z m where
  multiple (g : 𝔾) : (𝓛.move N g).Multiple B m
  out : ∃ P, N.IsMap P E ∧ Z = fun D => (N.Γ (D - E)).map P

variable [Nonempty ℒ]

variable (ring : ∀ D, 𝓛.IsRing 𝔫 D) (h : 𝓛.IsCoker N Z E m)
include ring h

end Levels
end FormsAsCovers.Blur.Image
