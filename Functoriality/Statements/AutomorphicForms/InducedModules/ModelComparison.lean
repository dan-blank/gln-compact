import Functoriality.Statements.Statements.LanglandsQuotients.InducedIrreducible
import Functoriality.Statements.Statements.LanglandsQuotients.Duality
import Functoriality.Statements.Statements.AutomorphicRepresentations.FormalSumStatements
import Functoriality.Statements.AutomorphicForms.Parameters.IsobaricSums
import Functoriality.Statements.AutomorphicForms.InducedModules.OrthogonalProjection
section
open NumberField
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.ModelComparison₃
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands
theorem res_add (a b : Multiset (SymmetricPowerDeduction.RI × ℝ)) : restrictRealParameterToComplex (a + b) = restrictRealParameterToComplex a + restrictRealParameterToComplex b := by
  simp [restrictRealParameterToComplex, Multiset.add_bind]
theorem mem_right {φ : Multiset (SymmetricPowerDeduction.RI × ℝ)} {a : SymmetricPowerDeduction.RI × ℝ} {c : ℕ+ × ℝ} (ha : a.1 = .inr c) (h : a ∈ φ) :
    ((((c.1 : ℕ) : ℤ), (a.2 : ℂ) + c.2 * Complex.I) : ℤ × ℂ) ∈ restrictRealParameterToComplex φ :=
  Multiset.mem_bind.2 ⟨a, h, by simp [ha]⟩
theorem count_le {a : SymmetricPowerDeduction.RI × ℝ} {c : ℕ+ × ℝ} (ha : a.1 = .inr c) (φ : Multiset (SymmetricPowerDeduction.RI × ℝ)) :
    φ.count a ≤ (restrictRealParameterToComplex φ).count ((((c.1 : ℕ) : ℤ), (a.2 : ℂ) + c.2 * Complex.I) : ℤ × ℂ) := by
  induction φ using Multiset.induction_on with
  | empty => simp
  | cons b φ ih =>
    rw [← Multiset.singleton_add, res_add, Multiset.count_add, Multiset.count_add]
    refine Nat.add_le_add ?_ ih
    rw [Multiset.count_singleton]
    split_ifs with e
    · subst e
      exact Multiset.one_le_count_iff_mem.2 (mem_right ha (Multiset.mem_singleton_self _))
    · exact Nat.zero_le _
theorem noRep {φ : Multiset (SymmetricPowerDeduction.RI × ℝ)} {N : ℕ} {g : Fin N → ℤ × ℂ} (h : restrictRealParameterToComplex φ = Finset.univ.val.map g)
    (hi : ∀ i j, (g i).1 ≠ 0 → g i = g j → i = j) : NoRep φ := by
  intro a ha hr
  obtain ⟨c, hc⟩ : ∃ c, a.1 = .inr c := by
    rcases e : a.1 with b | c
    · simp [e] at hr
    · exact ⟨c, rfl⟩
  refine (count_le hc φ).trans ?_
  rw [h, Multiset.count_map]
  show (Finset.filter _ Finset.univ).card ≤ 1
  refine Finset.card_le_one.2 fun i hi' j hj => ?_
  have e1 := (Finset.mem_filter.1 hi').2
  have e2 := (Finset.mem_filter.1 hj).2
  refine hi i j ?_ (e1.symm.trans e2)
  rw [← e1]
  simp
end InducedModule.ModelComparison₃
end
end
