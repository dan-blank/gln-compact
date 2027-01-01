import GaussianModel.Varieties.WeilCohomology.Morphisms
import GaussianModel.Varieties.BlockProducts
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness

noncomputable section
namespace Arakelov
open MvPolynomial GaussianVarieties GaussianVarieties.Statement GaussianVarieties.Weil
variable {X Y : Factor}

def IsFormula (f : X.points Qbar → Y.points Qbar) (n : ℕ) (F : Y.Var → MvPolynomial X.Var ℤ) : Prop :=
  (∀ j, (F j).IsHomogeneous n) ∧ ∀ x, LiesOnLine₂ (fun j => aeval x.1.rep (F j)) (f x)

theorem exists_multiple {σ J : Type} [Finite J] (F : J → MvPolynomial σ ℚ) : ∃ c ≠ (0 : ℤ), ∃ G : J → _, ∀ j, map (algebraMap ℤ ℚ) (G j) = c • F j := by
  let _ := MvPolynomial.algebraMvPolynomial (R := ℤ) (S := ℚ) (σ := σ)
  obtain ⟨⟨_, c, n, rfl⟩, h⟩ := IsLocalization.exist_integer_multiples_of_finite ((nonZeroDivisors ℤ).map (C (σ := σ))) F
  choose G h using h
  exact ⟨c, nonZeroDivisors.ne_zero n, G, by simpa [Algebra.smul_def] using h⟩

theorem eventually_formula (f : Morphism X Y) (x : X.points Qbar) : ∀ᶠ n in .atTop, ∃ F, IsFormula f n F ∧ ∃ j, aeval x.1.rep (F j) ≠ 0 := by
  obtain ⟨n, F, h, z, o⟩ := f.regular x
  obtain ⟨c, p, G, e⟩ := exists_multiple F
  obtain ⟨l, k⟩ := exists_rep x
  have val (v : _ → Qbar) (j) : aeval v (G j) = c * aeval v (F j) := by rw [← aeval_map_algebraMap ℚ, e]; simp
  filter_upwards [Filter.eventually_ge_atTop n] with m le
  refine ⟨(G · * .X l ^ (m - n)), ⟨fun j => ?_, fun y => LiesOnLine₂.mul (o y) (c * y.1.rep l ^ (m - n)) fun j => by simp [val]; ring⟩, z.imp fun j z => by simp [*]⟩
  convert (IsHomogeneous.of_map (algebraMap ℤ ℚ).injective_int (e j ▸ zsmul_mem (K := homogeneousSubmodule ..) (h j) c)).mul (isHomogeneous_X_pow l _); omega

end Arakelov
