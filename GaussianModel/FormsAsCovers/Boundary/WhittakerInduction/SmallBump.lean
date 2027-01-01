import GaussianModel.FormsAsCovers.Boundary.Basic
import GaussianModel.FormsAsCovers.Boundary.WhittakerInduction.UnipotentOrbits
import GaussianModel.FormsAsCovers.Boundary.WhittakerInduction.RadonMeasures

noncomputable section
namespace FormsAsCovers.Boundary
open Grand Grand.Limit Filter Topology Set Support
open Matrix hiding vec
variable {P : Type} {n j : ℕ} [HasField n] {S : Support P n} {early late : Test (Fin n) ℝ →ₗ[ℝ] P → ℝ} {E : Type*} [Values E]
  {l l' : Multiset (P → ℝ)} {u Ψ : P → ℝ} {K K' : Set (Frame n (j + 1))} {w : Frame n (j + 1) → ℝ} {φ ψ : Test (Fin n) ℝ} {v : AdelicVector n} {Λ : Frame n j}

theorem Indep.near {Q} (h : Indep Λ) (low : IsLower Q) (q : Q l) : Near late Q l Λ := by
  choose g b using fun i => exists_isBump (h.ne_zero i)
  exact ⟨g, b, low q (.of_subset fun _ => by simp +contextual)⟩

variable [Divisors P]

theorem Fits.mono (h : Fits S late l K) (le : Under l' l) (d : ∀ u ∈ l', S.IsDiv u) : Fits S late l' K :=
  ⟨h.1, h.2, d, fun Λ m => (h.near Λ m).mono isLower_vertical le⟩

end FormsAsCovers.Boundary
