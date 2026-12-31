import Mathlib
import AnabelianGeometry.Foundations.Curves.GoodReduction.Statements
import AnabelianGeometry.Foundations.Curves.ReductionOfAction.Part02
import AnabelianGeometry.Foundations.Curves.ReductionOfAction.ConjugateStabilizers
import AnabelianGeometry.Foundations.FundamentalGroups.TowerMatching.ConstantField

noncomputable section

namespace PadicSections
namespace G
namespace ReducedActionConjugation

open B

variable {p l n : ℕ} {K L A L' A' : Type} [Field K] [Field L] [Field A] [Algebra (HE.Cl K) L]
  [Algebra L A] [Field L'] [Field A'] [Algebra (HR.kF (K := K) p) L'] [Algebra L' A']
  {S : Fin n → HPlace (HE.Cl K) L} {S' : Fin n → HPlace (HR.kF (K := K) p) L'}
  {W : ValuationSubring (twT (HE.Cl K) L A l (Set.range S))}
  (r : W →+* twT (HR.kF (K := K) p) L' A' l (Set.range S'))
  (hr : Function.Surjective r) (hk : ∀ a : W, r a = 0 ↔ W.valuation (a : twT (HE.Cl K) L A l (Set.range S)) < 1)
  (gh : twT (HE.Cl K) L A l (Set.range S) ≃+* twT (HE.Cl K) L A l (Set.range S))
  (hW : W.comap gh.toRingHom = W) (σL : L ≃+* L)

include hW in
theorem mem_gh (a : twT (HE.Cl K) L A l (Set.range S)) : gh a ∈ W ↔ a ∈ W := by
  have : a ∈ W.comap gh.toRingHom ↔ a ∈ W := by rw [hW]
  exact this

theorem ph_apply (a : W) (h : gh a ∈ W) :
    ReducedAutomorphismAction.phb r hr hk gh hW (r a) = r ⟨gh a, h⟩ := by
  rw [ReducedAutomorphismAction.phb_apply]; rfl

variable (hgh : ∀ y : L, gh (algebraMap L _ y) = algebraMap L _ (σL y))

include hgh in
theorem ph_alg (x : L) (h : algebraMap L _ x ∈ W) :
    ∃ h' : algebraMap L _ (σL x) ∈ W, ReducedAutomorphismAction.phb r hr hk gh hW (r ⟨_, h⟩) = r ⟨_, h'⟩ := by
  have h' : algebraMap L _ (σL x) ∈ W := by rw [← hgh, mem_gh gh hW]; exact h
  refine ⟨h', ?_⟩
  rw [ph_apply r hr hk gh hW _ ((mem_gh gh hW _).mpr h)]
  exact congrArg r (Subtype.ext (hgh x))

end ReducedActionConjugation
end G
end PadicSections
