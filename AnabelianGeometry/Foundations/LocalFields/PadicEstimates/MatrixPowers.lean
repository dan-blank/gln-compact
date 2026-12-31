import Mathlib
import AnabelianGeometry.Foundations.LocalFields.PadicEstimates.MatrixBinomial
noncomputable section
open Classical Matrix
namespace PadicSections.G.SectionDatumSenTheory

variable {l : ℕ} [Fact l.Prime] {n : Type} [Fintype n] [DecidableEq n]

theorem prime_cast_real_pos : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos

theorem one_le_cast_prime : (1 : ℝ) ≤ l := by exact_mod_cast (Fact.out : l.Prime).one_lt.le

end PadicSections.G.SectionDatumSenTheory
