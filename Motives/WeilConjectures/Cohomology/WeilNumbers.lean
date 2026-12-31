import Motives.WeilConjectures.Classical.LangWeil
import Motives.WeilConjectures.Cohomology.Multiplicity
import Motives.WeilConjectures.Basic

open AlgebraicGeometry Asymptotics CategoryTheory Filter Multiset

universe u
namespace Weil

variable {M : Multiset (Multiplicative ℤ × ℂˣ)} {F : Type u} [Field F] [Finite F] {d : ℕ}
  (pure : ∀ x ∈ M, relativeSize F x = 1)
include pure

section
variable {n : ℕ → ℤ} (eq : ∀ r, tr M (r + 1) = n r)
include eq

theorem isIntegral_of_pure {x} (hx : x ∈ M) : IsIntegral ℤ x.2.1 := by
  classical
  obtain ⟨P, hP⟩ := exists_pow_eq_sum (tr_eq_sum_count subset_rfl) (injOn_of_pure pure)
    (mem_toFinset.2 hx) (by simp [hx, zpow_ne_zero]) (by simp)
  suffices le : (Algebra.adjoin ℤ {x.2.1}).toSubmodule ≤ .span ℤ (P.support.image P.coeff) from
    isIntegral_of_submodule_noetherian _ (isNoetherian_of_le le) _
      (Algebra.self_mem_adjoin_singleton ℤ _)
  rw [Algebra.adjoin_eq_span, Submodule.span_le, ← Submonoid.powers_eq_closure, Finset.coe_image]
  rintro _ ⟨r, rfl⟩
  exact (Submodule.mem_span_image_finset_iff_exists_fun' ℤ).2
    ⟨(n <| r + ·), by simp [hP r, eq, mul_comm (P.coeff _)]⟩

end

end Weil
