import AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.HyperbolicMarkedExtension
import AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Assembly.MovingCuspExistence

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension Pointwise
def SurfaceGroupCuspidalElements : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (F : Type) [Group F] [TopologicalSpace F] [Pf F] (S : CuspidalExtension.ProPSurfaceGroup p g n F), 2 < 2 * g + n → (∀ x y, IsTrivialOrCuspidal S x → IsTrivialOrCuspidal S y → IsTrivialOrCuspidal S (x * y * x⁻¹ * y⁻¹) → Commute x y) ∧
  (∀ i s y, s ≠ 1 → Commute y (S.c i s) → ∃ t, y = S.c i t) ∧ (∀ i i' s t y, s ≠ 1 → y * S.c i s * y⁻¹ = S.c i' t → i = i' ∧ s = t ∧ ∃ u, y = S.c i u) ∧
  ∀ (H : Subgroup F) (x : F), H.index ≠ 0 → (∀ y ∈ H, Commute y x) → x = 1
def BoundsOnEachCusp {p : ℕ} [Fact p.Prime] {g n j : ℕ} {F : Type} [Group F] [TopologicalSpace F] (S : CuspidalExtension.ProPSurfaceGroup p g n F) (o : F → TestFunctionFunctional p (Fin j → F)) : Prop :=
  ∀ i k (φ : LocallyConstant (Fin j → F) (ZMod (p ^ k))), (∀ t, φ (MulAut.conj (S.c i (ofAdd 1)) ∘ t) = φ t) → (∀ s, φ (S.c i ∘ s) = 0) → o (S.c i (ofAdd 1)) k φ = 0
def HR : Prop := ∀ (p : ℕ) [Fact p.Prime] (g n : ℕ) (F : Type) [Group F] [TopologicalSpace F] [Pf F] (S : CuspidalExtension.ProPSurfaceGroup p g n F) (j : ℕ) (o : F → TestFunctionFunctional p (Fin j → F)), 2 < 2 * g + n → Zce o → BoundsOnEachCusp S o → IsCoboundaryOnCusps S o
end ProPGrothendieck.MarkedExtensions₂
