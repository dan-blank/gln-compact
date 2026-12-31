import Mathlib
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup

noncomputable section

namespace PadicSections
namespace G
namespace HE

variable {K : Type} [Field K] (p l : ℕ) (D : Datum K)

def algebraicConstants : Set D.Om := {x | ∃ n : ℕ, 1 ≤ n ∧ x ^ (p ^ n) = x}

def IsEquivariantConstantEmbedding (io : D.Om → Cl K) : Prop :=
  Set.InjOn io (algebraicConstants p D) ∧ Set.MapsTo io (algebraicConstants p D) (kSet (K := K) p) ∧ io 1 = 1 ∧
  (∀ x ∈ algebraicConstants p D, ∀ y ∈ algebraicConstants p D, io (x + y) = io x + io y ∧ io (x * y) = io x * io y) ∧
  ∀ (g : GK K), ∀ x ∈ algebraicConstants p D, io (g • x) = g (io x)

def IsFiniteOrderGaloisCharacter (io : D.Om → Cl K) (m b : ℕ) (be : D.Om) (f : GK K → Cl K) : Prop :=
  (∀ g ∈ GLa l D m b, ∀ h ∈ GLa l D m b, f (g * h) = f g * f h) ∧
  (∃ N, OpenNormalIn (GLa l D m b) N ∧ ∀ g ∈ N, f g = 1) ∧
  (∀ g ∈ GLa l D m b, f g ^ (Qb l D b - 1) = 1) ∧
  ∀ i, be ∈ D.R i → (∀ z ∈ rootsField D.Om l b, z ∈ D.R i) → AA D fun u =>
    ∀ ph ∈ GLa l D m b, ∀ n, Fr p ph u n → ∀ z ∈ rootsField D.Om l b,
      D.ev i u z = (D.ev i u be) ^ ((p ^ n - 1) / (Qb l D b - 1)) → f ph = io z

def EmbeddingWithCharacters (io : D.Om → Cl K) (ch : ℕ → ℕ → D.Om → GK K → Cl K) : Prop :=
  IsEquivariantConstantEmbedding p D io ∧
  (∀ m b, 1 ≤ b → ∀ be ∈ LevelCompositumField l D m b, be ≠ 0 → IsFiniteOrderGaloisCharacter p l D io m b be (ch m b be)) ∧
  (∀ m b, 1 ≤ b → ∀ be ∈ LevelCompositumField l D m b, ∀ ga ∈ LevelCompositumField l D m b, be ≠ 0 → ga ≠ 0 →
    ∀ g ∈ GLa l D m b, ch m b (be * ga) g = ch m b be g * ch m b ga g) ∧
  (∀ m b, 1 ≤ b → ∀ be ∈ LevelCompositumField l D m b, be ≠ 0 → ∀ (s : GK K), ∀ g ∈ GLa l D m b,
    ch m b (s • be) (s * g * s⁻¹) = s (ch m b be g)) ∧
  (∀ m b m' b', 1 ≤ b → m ≤ m' → b ≤ b' → ∀ be ∈ LevelCompositumField l D m b, be ≠ 0 → ∀ g ∈ GLa l D m' b',
    ch m' b' be g ^ ((Qb l D b' - 1) / (Qb l D b - 1)) = ch m b be g) ∧
  (∀ m b, 1 ≤ b → ∀ c ∈ LevelCompositumField l D m b, c ∈ algebraicConstants p D → c ≠ 0 → ∀ g ∈ GLa l D m b,
    ∀ w : Cl K, w ^ (Qb l D b - 1) = io c → ch m b c g = g w / w)

def KummerClassVanishes (m : ℕ) (x : D.Om) : Prop :=
  ∀ g ∈ barPart (K := K) p (D.Km m).fixingSubgroup, InKummerKernel p l D m x g

def P0 (m : ℕ) (t : D.Om) : Prop :=
  KummerClassVanishes p l D m t ∨ KummerClassVanishes p l D m (t - 1) ∨ KummerClassVanishes p l D m ((t - 1) / t)

end HE

end G
end PadicSections
