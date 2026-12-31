import AnabelianGeometry.Foundations.ModuliSpaces.AdditionalMarkings.Defs
import AnabelianGeometry.Foundations.FieldTheory.Ultralimit.BoundedDegreeField

namespace PadicSections
namespace G
namespace AdditionalMarkingTuples
open B HR LabelledCurveModuli
noncomputable section
abbrev CurvePlacePredicate (n : ℕ) (σ μ : Type) : Type 1 := ∀ (k : Type) [Field k] (X : Cu k n), (σ → HPlace k X.L) → (μ → k) → Prop
def IsUltralimitCurve {k : Type} [Field k] {n : ℕ} (g : ℕ) (U : Ultrafilter ℕ) (X : ℕ → Cu k n) (Y : Cu (UltralimitFunctionField.UP U fun _ => k) n)
    (io : Y.L →ₐ[UltralimitFunctionField.UP U fun _ => k] UltralimitFunctionField.UP U fun i => (X i).L) (pl : (∀ i, HPlace k (X i).L) → HPlace (UltralimitFunctionField.UP U fun _ => k) Y.L) : Prop :=
  IsHyperbolicCurveData _ Y.L Y.A g Y.S ∧ Set.range io = UltralimitFunctionField.BoundedDegreeClasses (k := fun _ => k) (L := fun i => (X i).L) U ∧ (∀ P x, x ∈ (pl P).1 ↔ io x ∈ UltralimitFunctionField.limitPlaceSet (U := U) P) ∧
  Function.Surjective pl ∧ (∀ P Q, pl P = pl Q ↔ ∀ᶠ i in (U : Filter ℕ), P i = Q i) ∧ ∀ c, Y.S c = pl fun i => (X i).S c
def StableUnderIsoAndLimits (g : ℕ) {n : ℕ} {σ μ : Type} (Pq : CurvePlacePredicate n σ μ) : Prop :=
  (∀ (k k' : Type) [Field k] [Field k'] [IsAlgClosed k] [IsAlgClosed k'] (X : Cu k n) (X' : Cu k' n), IsHyperbolicCurveData k X.L X.A g X.S →
    IsHyperbolicCurveData k' X'.L X'.A g X'.S → ∀ (s : k ≃+* k') (θ : X.L ≃+* X'.L), IsLabelledHomOver X X' s θ → ∀ u u' t,
    (∀ a f, f ∈ (u a).1 ↔ θ f ∈ (u' a).1) → Pq k X u t → Pq k' X' u' (s ∘ t)) ∧
  ∀ (k : Type) [Field k] [IsAlgClosed k] (U : Ultrafilter ℕ) (X : ℕ → Cu k n), (∀ i, IsHyperbolicCurveData k (X i).L (X i).A g (X i).S) →
    ∀ Y io pl, IsUltralimitCurve g U X Y io pl → ∀ (u : σ → ∀ i, HPlace k (X i).L) (t : μ → ℕ → k),
    Pq _ Y (fun a => pl (u a)) (fun a => UltralimitFunctionField.mk U (t a)) ↔ ∀ᶠ i in (U : Filter ℕ), Pq k (X i) (fun a => u a i) fun a => t a i
def Q0 : Prop := ∀ (g n : ℕ) (k : Type) [Field k] [IsAlgClosed k] (U : Ultrafilter ℕ) (X : ℕ → Cu k n),
  (∀ i, IsHyperbolicCurveData k (X i).L (X i).A g (X i).S) → IsAlgClosed (UltralimitFunctionField.UP U fun _ => k) ∧ ∃ Y io pl, IsUltralimitCurve g U X Y io pl
def Q2 : Prop := ∀ g n s j : ℕ, 2 * g + 2 ≤ s + n → StableUnderIsoAndLimits g (fun _ _ X u t => ∃ x, IsAdditionalMarkingBasis X g (u ∘ some) x (t ∘ some) ∧
  ValAt (u none) (x j) (t none) : CurvePlacePredicate n (Option (Fin (s + 1))) (Option (CanonicalBasisIndex g (s + n))))
def S1 : Prop := ∀ p g n : ℕ, p.Prime → ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k p], PadicSections.V.IsAlgebraicOverFiniteField k → ∀ X : ℕ → Cu k n,
  (∀ i, IsHyperbolicCurveData k (X i).L (X i).A g (X i).S) → ∃ 𝓛, ∃ N : ℕ, 1 ≤ N ∧ {i | (TT (X i) g 𝓛).encard = N}.Infinite

end
end AdditionalMarkingTuples
end G
end PadicSections
