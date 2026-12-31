import Mathlib
import AnabelianGeometry.Foundations.LFunctions.GeometricTower.FrobeniusFiniteness

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusTowerRestriction

open B GeometricTowerFields

def iS {p : ℕ} {K : Type} [Field K] (σ : HE.GK K) : LL p K ≃+* LL p K where
  toFun y := ⟨σ y, constantExtensionGaloisStable_holds p K σ y y.2⟩
  invFun y := ⟨σ.symm y, constantExtensionGaloisStable_holds p K σ.symm y y.2⟩
  left_inv y := Subtype.ext (σ.symm_apply_apply _)
  right_inv y := Subtype.ext (σ.apply_symm_apply _)
  map_mul' y z := Subtype.ext (map_mul σ _ _)
  map_add' y z := Subtype.ext (map_add σ _ _)

def IsGeometricPlaceOver (p : ℕ) (K : Type) [Field K] (S : Set (ValuationSubring K))
    (V0 : ValuationSubring (LL p K)) : Prop :=
  (∀ c : kk p K, algebraMap (kk p K) (LL p K) c ∈ V0) ∧ V0 ≠ ⊤ ∧
    V0.comap (algebraMap K (LL p K)) ∈ S

theorem over_iff {p : ℕ} {K : Type} [Field K] {S : Set (ValuationSubring K)} (E : Type) [Field E]
    [Algebra (LL p K) E] (W : ValuationSubring E) :
    twOverSet (kk p K) (LL p K) (SL p K S) E W ↔ IsGeometricPlaceOver p K S (W.comap (algebraMap (LL p K) E)) := by
  constructor
  · rintro ⟨V, hV, h⟩
    rw [h]
    exact ⟨V.2.1, V.2.2, hV⟩
  · intro h
    exact ⟨⟨_, h.1, h.2.1⟩, h.2.2, rfl⟩

end FrobeniusTowerRestriction
end G
end PadicSections
