import Mathlib
import AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.Implications

universe u

namespace PadicSections
namespace Z
open PadicSections.B PadicSections.O

namespace DlogFrobeniusDerivation

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

theorem differential_pow_charP {q : ℕ} [CharP F q] (g : F) : dd (k := k) (g ^ q) = 0 := by
  rw [dd, Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul F, CharP.cast_eq_zero, zero_smul]

theorem dd_frobenius_decomposition {q : ℕ} [CharP F q] (t : F) (g : Fin q → F) :
    dd (k := k) (∑ j : Fin q, g j ^ q * t ^ (j : ℕ)) =
      (∑ j : Fin q, ((j : ℕ) : F) * g j ^ q * t ^ ((j : ℕ) - 1)) • dd (k := k) t := by
  rw [Finset.sum_smul, dd, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h0 : KaehlerDifferential.D k F (g j ^ q) = 0 := differential_pow_charP (k := k) (g j)
  rw [Derivation.leibniz, h0, smul_zero, add_zero, Derivation.leibniz_pow,
    ← Nat.cast_smul_eq_nsmul F, smul_smul, smul_smul]
  congr 1
  ring

end DlogFrobeniusDerivation

theorem formsSpannedByDUniformizerImplication_holds (q : ℕ) : FormsSpannedByDUniformizerImplication.{u} q := by
  intro hF k F _ _ _ _ _ hq hfun V t ht ω
  have : CharP F q := charP_of_injective_algebraMap (algebraMap k F).injective q
  have htop : (⊤ : Submodule F (KaehlerDifferential k F)) ≤ Submodule.span F {dd (k := k) t} := by
    rw [← KaehlerDifferential.span_range_derivation, Submodule.span_le]
    rintro _ ⟨f, rfl⟩
    obtain ⟨g, hg⟩ := hF k F hq hfun V t ht f
    change dd (k := k) f ∈ _
    rw [hg, DlogFrobeniusDerivation.dd_frobenius_decomposition]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  obtain ⟨h, hh⟩ := Submodule.mem_span_singleton.1 (htop Submodule.mem_top : ω ∈ _)
  exact ⟨h, hh.symm⟩

end Z
end PadicSections
