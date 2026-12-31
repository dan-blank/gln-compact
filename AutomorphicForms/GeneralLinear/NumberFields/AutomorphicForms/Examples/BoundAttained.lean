import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Examples.SharpBoundStatement
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.MaassNewformsLeastEigenvalue.Steps
import AutomorphicForms.GeneralLinear.EveryPlace.Assembly

open NumberField Filter RamanujanSelberg
open scoped Classical

namespace GeneralLinearForms.Examples₂
open GeneralLinearForms.Main.Top GeneralLinearForms.ClassicalForms GeneralLinearForms.RankinSelbergDefinitions

theorem hecke_eigen_sy {n N : ℕ} (χ : DirichletCharacter ℂ N) {m : ℕ} (hm : m ≠ 0) {ψ : GL (Fin (n + 1)) ℝ → ℂ} {c : ℂ} (h : Tm χ m ψ = fun x => c * ψ x) (g) :
    Tm χ m (LaplaceEigenvalues.sy ψ) g = c * LaplaceEigenvalues.sy ψ g := by
  have e (x) : Tm χ m (ClassicalHecke.pl ψ) x = c * ClassicalHecke.pl ψ x := by
    rw [(s_ClassicalHecke_St_tmL n N χ m).2 hm, h, ClassicalHecke.pl, ClassicalHecke.pl]; split_ifs <;> simp
  change _ = c * (ClassicalHecke.pl ψ g + ClassicalHecke.pl ψ (g * LaplaceEigenvalues.ep))
  rw [mul_add, ← e, ← e, Tm, Tm, Tm, ← mul_add, ← Finset.sum_add_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun C _ => ?_)
  rw [← mul_add, ← mul_assoc]; rfl

end GeneralLinearForms.Examples₂
