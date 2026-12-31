import GaussianModel.Foundations.Laurent.Dirichlet.HarmonicMeasure
import GaussianModel.Foundations.Laurent.Dirichlet.Fourier
import GaussianModel.Foundations.Laurent.Series.Ultrapower

noncomputable section
namespace GaussianFoundations.Laurent.Dirichlet
open Set Function Filter Topology MeasureTheory Label Ser

variable {F F' : Type} [OpField F] [OpField F'] {φ : F →ₒ F'} {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [CGroup G]
  {U : Ultrafilter ℕ} {X X' : ℕ → Ser (Ser F)} {Z Z' : Ser (Ser (UltraPower F U))}

structure Limit (X : ℕ → Ser (Ser F)) (Z : Ser (Ser (UltraPower F U))) : Prop where
  bounded : ∃ m : ℤ, Z ∈ Val₂ m m ∧ ∀ n, X n ∈ Val₂ m m
  eq (i j) : coeff i (coeff j Z) = UltraPower.mk U fun n => coeff i (coeff j (X n))

namespace Limit

theorem mul : Limit X Z → Limit X' Z' → Limit (fun n => X n * X' n) (Z * Z') := fun ⟨⟨m, h, k⟩, e⟩ ⟨⟨m', h', k'⟩, e'⟩ =>
  ⟨⟨m + m', mod_cast Val₂.mul h h', fun n => mod_cast Val₂.mul (k n) (k' n)⟩, fun i j => by
    simp only [coeff₂_mul h h', coeff₂_mul (k _) (k' _), e, e', ← map_mul, ← map_sum]; congr 1; ext; simp⟩

end Limit

end GaussianFoundations.Laurent.Dirichlet
