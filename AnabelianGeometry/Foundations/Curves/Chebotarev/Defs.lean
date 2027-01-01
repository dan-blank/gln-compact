import AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.IntermediateStatements
import AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionFiniteField.Statement

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldChebotarev

def ChebSet {ka E E₁ : Type} [Field ka] [Field E] [Algebra ka E] [Field E₁] [Algebra E E₁]
    (σ : E₁ ≃ₐ[E] E₁) : Set (ValuationSubring E) :=
  {v : ValuationSubring E | v ≠ ⊤ ∧ ∃ w : ValuationSubring E₁, w.comap (algebraMap E E₁) = v ∧
      (∀ a, σ a ∈ w ↔ a ∈ w) ∧
      ∀ a ∈ w, w.valuation (σ a - a ^ Nat.card (IsLocalRing.ResidueField v)) < 1}

def PowerClassCounts (X : Type) (τ : Equiv.Perm X) (Q g : ℕ) (h : ℕ → ℕ) : Prop :=
  ∀ r : ℕ, 1 ≤ r → 1 ≤ h r ∧ ∀ n : ℕ, 2 * g ≤ n + 1 →
    ((AbsoluteGrothendieck.ClassGroupPTorsion.Eff (τ ^ r) n).ncard : ℤ) * ((Q : ℤ) ^ r - 1) = (h r : ℤ) * (((Q : ℤ) ^ r) ^ (n + 1 - g) - 1)

def FinFix (X : Type) (τ : Equiv.Perm X) : Prop :=
  ∀ m : ℕ, 1 ≤ m → {x : X | (τ ^ m) x = x}.Finite

structure ConstantExtensionTwist (ka E E₁ : Type) [Field ka] [Field E] [Algebra ka E] [Field E₁] [Algebra E E₁]
    (σ : E₁ ≃ₐ[E] E₁) where
  k : Type
  L : Type
  [fk : Field k]
  [fL : Field L]
  [akL : Algebra k L]
  [aEL : Algebra E₁ L]
  ac : IsAlgClosed k
  fun_field : B.IsFunField k L
  gen : Algebra.adjoin k (Set.range (algebraMap E₁ L)) = ⊤
  ps : B.ConstantPreservingAut₃ k L
  o : ℕ
  a : ℕ
  o_pos : 1 ≤ o
  a_pos : 1 ≤ a
  frob : ∀ c : k, ps.σ (algebraMap k L c) = algebraMap k L (c ^ (Nat.card ka ^ a))
  orb : ∀ x : L, {y : L | ∃ m : ℕ, (⇑ps.σ)^[m] x = y}.Finite
  res : ∀ s : ℕ, s % o = 1 % o → ∀ x : E₁, (⇑ps.σ)^[s] (algebraMap E₁ L x) = algebraMap E₁ L (σ x)

attribute [instance] ConstantExtensionTwist.fk ConstantExtensionTwist.fL ConstantExtensionTwist.akL ConstantExtensionTwist.aEL

end FunctionFieldChebotarev
end G
end PadicSections
