import GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.FixedSections.SquareEquations

set_option maxHeartbeats 400000
noncomputable section
namespace FormsAsCovers.Blur.ModuleRanks.Fixed
open GaussianFoundations GaussianFoundations.Laurent Filter Topology Grand FormsAsCovers.Blur.True Diagonal Set
open QuaternionForms (Gauge)
open Grand.Variety (late ev od)
open scoped ENNReal NNReal FormsAsCovers.Blur.True

theorem len_blur {R R₂ Λ : Type} [Sections R] [Ring R₂] [Ring Λ] {N : SubquotientModule₂ ℚ R Λ} {y : R → R₂} (one : y 1 = 1) (Φ 𝔞 G T t) : (N.blur Φ y 𝔞 T).len G t = ((N.box Φ).cut 𝔞).len G (t, T) := by
  have (B : SubquotientModule₂ (ℚ × ℚ) R₂ Λ) : (B.slice y T).len G t = B.len G (t, T) := by simp only [SubquotientModule₂.len, SubquotientModule₂.part, one]
  exact this _

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝓖 : Setting L n} {𝔾 : Subgroup (GL (Fin n) 𝔸)} {V : Submodule ℚ (Grand.Test (Fin n) ℝ)}
  {stable : ∀ (g : 𝔾) (v : V), g.1 • v.1 ∈ V} {A : Set (Op (Sht (matrices L) n))} {M : HodgeModel (ground 𝓖) 𝓖 𝔾 V stable A} [NeZero (2 * frank n - 2)]
  (Q : HodgeSquare M) {γ : ℕ → V} (mem : ∀ i, (γ i).1 ∈ thetas n) {𝔎 ℒ : Type} [Group 𝔎] [Preorder ℒ] [OrderBot ℒ]
local notation "𝕊" => Q.square mem

end FormsAsCovers.Blur.ModuleRanks.Fixed
