import GaussianModel.FormsAsCovers.SheafTests.Complexes.Limit.FarTestNaturality

noncomputable section
namespace FormsAsCovers.Boundary.Flat
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes FormsAsCovers.Tests FormsAsCovers.Tests.Mods FormsAsCovers.Tests.Limit Filter Topology Real
open scoped NNReal
section
variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} [NeZero r] {𝔸 : Axes 𝒜 r}

section
variable {R : Type} [Ring R] [BigLength R] {E : 𝔸.Mod R} {s : Scale r} {σ : Stability (𝔸.Mod R)} {w : ℕ}

def Banded (w : ℕ) (E : 𝔸.Mod R) : Prop := ∀ c, Lines.BoxCohomologyVanishesAbove c w ((𝔸.U R).obj E.obj) ∧ Lines.BoxCohomologyVanishesBelow c (-w) ((𝔸.U R).obj E.obj)

theorem banded (st : Standard s σ) (b : σ.Between (-(w * π)) (w * π) E) : Banded (w + r) E := fun c => by
  have u := st.turns_U.between b
  have := s.le; have := two_le_pi
  have arg z : r * -π ≤ r * Complex.arg z := by gcongr; exact (Complex.neg_pi_lt_arg z).le
  exact ⟨Lines.boxCohomologyVanishesAbove_of_below u.below (by grw [← arg]; push_cast; linarith), Lines.boxCohomologyVanishesBelow_of_above u.above (by grw [Complex.arg_le_pi]; push_cast; linarith)⟩

end

variable (t : ∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R], 𝔸.Mod R → ℝ) (Y : Form 𝒜)

end

open Cox Space Sheaves
variable {P Λ ι L : Type} [PseudoMetricSpace Λ] {k : ℕ} {Y : Space P} {D H : P → ℝ} {c : ℝ}

end FormsAsCovers.Boundary.Flat
