module
public import AbcConjecture.NumberFields.SuperellipticCurves.ExplicitBounds.Family.Statements.System

@[expose] public section

noncomputable section

namespace AbcNumberFields.CurveCount.SuperellipticExplicitBounds.Family

open MvPolynomial AbcNumberFields.CurveCount AbcNumberFields.V.EffectiveHeightInequalities

namespace SystemSize

theorem bounded_rename {σ τ : Type} {g : ℕ} {f : σ → τ} (hf : Function.Injective f) {P : MvPolynomial σ ℤ}
    (hP : Bounded g P) : Bounded g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [support_rename_of_injective hf, Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  simp_rw [coeff_rename_mapDomain f hf]
  exact hP.2

end SystemSize

end AbcNumberFields.CurveCount.SuperellipticExplicitBounds.Family
