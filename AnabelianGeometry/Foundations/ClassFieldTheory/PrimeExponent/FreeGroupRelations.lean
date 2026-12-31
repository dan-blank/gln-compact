import Mathlib
import AnabelianGeometry.Foundations.AutomorphicForms.ProModularity.MatrixProducts

set_option linter.unusedVariables false

noncomputable section

namespace PadicSections
namespace G
namespace PrimeExponentGaloisCohomology

open Classical Finset NumberField
open IsLocalRing
open MarkedProTwoPresentation (PS Un)

abbrev PresentationLetter (a d s : ℕ) : Type := Fin a ⊕ Fin d ⊕ (Fin s × Bool × Bool)
abbrev R0 (O σ τ : Type) [CommRing O] (s : ℕ) : Type := PS (σ ⊕ τ ⊕ (Fin s × Bool × Fin 2 × Fin 2)) O

variable (l : ℕ) [Fact l.Prime]

def IsCompleteUnramifiedBase (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] : Prop :=
  maximalIdeal O = Ideal.span {(l : O)} ∧ (l : O) ≠ 0 ∧ IsAdicComplete (maximalIdeal O) O ∧ IsAlgClosed (ResidueField O)

def IsFreeGroupMarking {a d s : ℕ} {Φ : Type} [Group Φ] [TopologicalSpace Φ] (x : PresentationLetter a d s → Φ) (e : Φ → Fin d → ZMod l)
    (q : Φ → Fin d → Fin d → ZMod l) (t : Φ → Fin d → Fin d → Fin d → ZMod l) : Prop :=
  IsLocallyConstant e ∧ IsLocallyConstant q ∧ IsLocallyConstant t ∧
    (∀ f g, e (f * g) = e f + e g ∧ ∀ i j, q (f * g) i j = q f i j + q g i j + e f i * e g j ∧
      ∀ m, t (f * g) i j m = t f i j m + t g i j m + e f i * q g j m + q f i j * e g m) ∧
    ∀ y i j m, e (x y) i = (if y = Sum.inr (Sum.inl i) then 1 else 0) ∧
      2 * q (x y) i j = e (x y) i * e (x y) j ∧ 4 * t (x y) i j m = e (x y) i * e (x y) j * e (x y) m

def LowRankConeCodimGe {d : ℕ} {κ₁ : Type} [Field κ₁] (ν : ℕ) (ε : Fin d → Fin d → Fin d → κ₁) : Prop :=
  ∀ (κ : Type) [Field κ] [Algebra κ₁ κ] (β : Fin d → κ),
    (Matrix.of fun a b => ∑ m, algebraMap κ₁ κ (ε a m b) * β m).rank < ν →
    ∀ T : Finset (Fin d), AlgebraicIndependent κ₁ (fun i : T => β i) → #T + ν ≤ d

def LR {d y₀ y₁ : ℕ} (ν : ℕ) (q : Fin y₀ → Fin d → Fin d → ZMod l) (t : Fin y₁ → Fin d → Fin d → Fin d → ZMod l) : Prop :=
  ∀ (κ₁ : Type) [Field κ₁] [Algebra (ZMod l) κ₁],
    (∀ μ : Fin y₀ → κ₁, μ ≠ 0 → ν ≤ (Matrix.of fun a b => ∑ i, μ i * algebraMap (ZMod l) κ₁ (q i a b)).rank) ∧
    ∀ μ : Fin y₁ → κ₁, μ ≠ 0 → LowRankConeCodimGe ν fun a m b => ∑ i, μ i * algebraMap (ZMod l) κ₁ (t i a m b)

def IsMarkedRelationSystem {a d s y₀ y₁ : ℕ} {Φ : Type} [Group Φ] [TopologicalSpace Φ] (x : PresentationLetter a d s → Φ) (r₀ : Fin y₀ → Φ) (r₁ : Fin y₁ → Φ) : Prop :=
  IsPresented l Φ x ∅ ∧ ∃ e q t, IsFreeGroupMarking l x e q t ∧ (∀ j, e (r₁ j) = 0 ∧ q (r₁ j) = 0) ∧
    LR l (3 * (y₀ + 2 * y₁) + 2) (fun i => q (r₀ i)) fun j => t (r₁ j)

end PrimeExponentGaloisCohomology
end G
end PadicSections
