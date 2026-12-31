import AnabelianGeometry.Foundations.Algebra.PsiTorsion.LocalizedSpan
import AnabelianGeometry.Foundations.Algebra.PsiOperator.PowerDivisibleByExpand

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace PsiBaseSubring

open FrobeniusLevelData Polynomial NilpotenceDefinitions PsiThetaBasic ThetaIterateLinear FrobeniusIteratesInSpan FrobeniusIterateAeval LocalizedSubring PsiOnPowers PsiIterateUnitTerm

variable {X : FrobeniusLevelData}

local notation "ψ" => PsiSemilinearData.psi X.Dt

theorem unif {ι : Type} (s : Finset ι) (P : ι → ℕ → Prop) (hmono : ∀ i C, P i C → P i (C + 1))
    (h : ∀ i ∈ s, ∃ C, P i C) : ∃ C, ∀ i ∈ s, P i C := by
  classical
  have hm : ∀ i C C', C ≤ C' → P i C → P i C' := by
    intro i C C' hCC' hP
    induction C', hCC' using Nat.le_induction with
    | base => exact hP
    | succ n _ ih => exact hmono i n ih
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨C1, h1⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    obtain ⟨C2, h2⟩ := h a (Finset.mem_insert_self a s)
    refine ⟨max C1 C2, fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact hm _ _ _ (le_max_right _ _) h2
    · exact hm _ _ _ (le_max_left _ _) (h1 i hi)

variable {La : Finset X.A} {S : X.A}

end PsiBaseSubring
end Hzk
end G
end PadicSections
