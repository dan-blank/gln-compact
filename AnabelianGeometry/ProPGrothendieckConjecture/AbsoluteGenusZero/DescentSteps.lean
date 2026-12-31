import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.Statement
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CuspSteps
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.InertiaSteps

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open Multiplicative ProPGrothendieck.CuspidalExtension ProPGrothendieck.SurfaceActionLimitTower IntermediateField
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open scoped Classical
section
variable {p : ℕ} [Fact p.Prime] {r : ℕ} {P : Type} [Group P] [TopologicalSpace P] (S : CuspidalExtension.ProPSurfaceGroup p 0 r P) {k F : Type} [Field k] [Field F] [Algebra k F] {M : IntermediateField k F} (h : Ge M →* P)
def CuspidalInertiaGroups : Set (Set P) := insert {1} {H | ∃ i q, H = Set.range fun t => q * S.c i t * q⁻¹}
def InertiaImage (V : ValuationSubring F) : Set P := h '' {s | ∀ x ∈ V, V.valuation (s.1 x - x) < 1}
variable {S} (u : Subgroup P → Cusp₂ S → k) (w : Subgroup P → F)
def IsLayerCoordinate (O : Subgroup P) (x : F) (v : Cusp₂ S → k) : Prop := M ≤ k⟮x⟯ ∧ (∀ s, h s ∈ O ↔ s.1 x = x) ∧ ∀ V a, IsPlaceTrivialOnConstants k V → InertiaImage h V = Set.range a.1 → V.valuation (x - algebraMap k F (v a)) < 1
def Og (γ : RingAut F) (g : k → k) : Prop := ∀ c, γ (algebraMap k F c) = algebraMap k F (g c)
def ActsByCuspidalAut (γ : RingAut F) (κ : CuspidalAut S) : Prop := (∀ z, γ z ∈ M ↔ z ∈ M) ∧ ∀ s s' : Ge M, (∀ z, s'.1 (γ z) = γ (s.1 z)) → h s' = κ.1.1 (h s)
end
def ForAllGenusZeroCurves (T : ∀ (p : ℕ) [Fact p.Prime] (r : ℕ) (P F : Type) [Group P] [TopologicalSpace P] [Field F] [Algebra (PadicAlgCl p) F] (M : IntermediateField (PadicAlgCl p) F), CuspidalExtension.ProPSurfaceGroup p 0 r P → (Ge M →* P) → Prop) : Prop :=
  ForAllGenusZeroSurfaceGroups fun p _ r P _ _ S => ∀ (F : Type) [Field F] [Algebra (PadicAlgCl p) F] [IsAlgClosed F] (M : IntermediateField (PadicAlgCl p) F) C h, p ≠ 2 → IsHyperbolicCurveProGroup p {p} (CuspidalInertiaGroups S) M C h → T p r P F M S h
def MotiveConstantFieldExtension : Prop := ∀ (p : ℕ) [Fact p.Prime] (Ω Γ H H' : Type) [Field Ω] [IsAlgClosed Ω] [Group Γ] [TopologicalSpace Γ] [AddCommGroup H] [Module ℂ_[p] H] [AddCommGroup H'] [Module ℂ_[p] H']
  (π : Γ → Ω → Ω) (η : Γ →* Module.End ℂ_[p] H) Z (ι : Ω →+* PadicAlgCl p) (φ : H' ≃ₗ[ℂ_[p]] H), p ≠ 2 → IsCutOutOfCurves π η Z → ∃ (Ω' : Type) (_ : Field Ω') (_ : Algebra (PadicAlgCl p) Ω') (_ : IsAlgClosed Ω') (r : ℕ)
    (C : Fin r → IntermediateField (PadicAlgCl p) Ω') (ε : _) (B : _), ∀ (Γ' : Type) [Group Γ'] [TopologicalSpace Γ'] [IsTopologicalGroup Γ'] (f : Γ' →* Γ) (π' : Γ' →* RingAut (PadicAlgCl p)) (η' : Γ' →* Module.End ℂ_[p] H'),
      Continuous f → (∀ z, IsOpen {γ | π' γ z = z}) → (∀ γ y, ι (π (f γ) y) = π' γ (ι y)) → (∀ γ l, φ (η' γ l) = η (f γ) (φ l)) → IsCurveMotiveRealization C (fun γ => π' γ) η' Z ε B
end ProPGrothendieck.AbsoluteGenusZero
