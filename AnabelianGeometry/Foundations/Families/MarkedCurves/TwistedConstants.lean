import Mathlib
import AnabelianGeometry.Foundations.Statements.MarkedCurves.AllGenera
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.FieldTransport.RiemannRochGenus

noncomputable section

namespace PadicSections
namespace G
namespace TwistedConstantsFunctionField

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]

abbrev twA (σ : k ≃+* k) : Algebra k L := ((algebraMap k L).comp (σ : k →+* k)).toAlgebra

theorem twistedAlgebra_algebraMap (σ : k ≃+* k) (c : k) : @algebraMap k L _ _ (twA σ) c = algebraMap k L (σ c) := rfl

def twistedConstantsPlace (σ : k ≃+* k) (V : HPlace k L) : @HPlace k L _ _ (twA σ) :=
  ⟨V.1, fun c => V.2.1 (σ c), V.2.2⟩

@[simp] theorem twistedConstantsPlace_val (σ : k ≃+* k) (V : HPlace k L) : (twistedConstantsPlace σ V).1 = V.1 := rfl

theorem overSet_iff (σ : k ≃+* k) (T : Set (HPlace k L)) (E : Type) [Field E] [Algebra L E]
    (W : ValuationSubring E) :
    @twOverSet k L _ _ (twA σ) (twistedConstantsPlace σ '' T) E _ _ W ↔ twOverSet k L T E W := by
  constructor
  · rintro ⟨V, ⟨V0, hV0, rfl⟩, h⟩
    exact ⟨V0, hV0, h⟩
  · rintro ⟨V0, hV0, h⟩
    exact ⟨twistedConstantsPlace σ V0, ⟨V0, hV0, rfl⟩, h⟩

theorem consts_iff (σ : k ≃+* k) (E : Type) [Field E] [Algebra L E] (W : ValuationSubring E) :
    (∀ c : k, algebraMap L E (@algebraMap k L _ _ (twA σ) c) ∈ W) ↔
      ∀ c : k, algebraMap L E (algebraMap k L c) ∈ W := by
  constructor
  · intro h c
    have := h (σ.symm c)
    rwa [twistedAlgebra_algebraMap, RingEquiv.apply_symm_apply] at this
  · intro h c
    exact h (σ c)

theorem unram_iff (σ : k ≃+* k) (T : Set (HPlace k L)) (E : IntermediateField L A) :
    @twUnramOff k L A _ _ (twA σ) _ _ (twistedConstantsPlace σ '' T) E ↔ twUnramOff k L A T E := by
  unfold twUnramOff
  constructor
  · intro H W hW hc hno
    exact H W hW ((consts_iff σ E W).2 hc) (fun h => hno ((overSet_iff σ T E W).1 h))
  · intro H W hW hc hno
    exact H W hW ((consts_iff σ E W).1 hc) (fun h => hno ((overSet_iff σ T E W).2 h))

theorem tower_twistedConstants_eq (σ : k ≃+* k) (l : ℕ) (T : Set (HPlace k L)) :
    @twT k L A _ _ (twA σ) _ _ l (twistedConstantsPlace σ '' T) = twT k L A l T := by
  unfold twT
  apply le_antisymm
  · refine iSup_le fun E => le_iSup_of_le ⟨E.1, E.2.1, E.2.2.1, E.2.2.2.1,
      (unram_iff σ T E.1).1 E.2.2.2.2⟩ le_rfl
  · refine iSup_le fun E => le_iSup_of_le ⟨E.1, E.2.1, E.2.2.1, E.2.2.2.1,
      (unram_iff σ T E.1).2 E.2.2.2.2⟩ le_rfl

theorem range_tw {n : ℕ} (σ : k ≃+* k) (S : Fin n → HPlace k L) :
    Set.range (fun i => twistedConstantsPlace σ (S i)) = twistedConstantsPlace σ '' Set.range S := by
  rw [← Set.range_comp]; rfl

end TwistedConstantsFunctionField
end G
end PadicSections
