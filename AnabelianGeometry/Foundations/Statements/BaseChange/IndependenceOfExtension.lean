import AnabelianGeometry.Foundations.Statements.BaseChange.NormAndCharacters
noncomputable section
open Classical Polynomial Matrix
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics
def H2 := ForAllConstantExtensions fun _ _ _ _ _ X Om _ k => ∀ (V V' : P X.kb X.L) (j j' : ℤ) (φ : ExtendedMatrixFamily X k → Om), {c : G X k ⧸ Kx k V | (fj V j c.out : Om) ≠ 0}.Finite ∧
  (∀ c : G X k, ∀ h ∈ Kx k V, (fj V j (h * c) : Om) = fj V j c ∧ (fj V j (c * h) : Om) = fj V j c) ∧
  ((∀ g h : ExtendedMatrixFamily X k, (∀ W, W ≠ V → W ≠ V' → h W = 1) → IsInPrincipalCongruenceLevel 0 h → φ (g * h) = φ g) → j ≠ 0 → j' ≠ 0 → hk V j (hk V' j' φ) = hk V' j' (hk V j φ))
def K2 := ForAllConstantExtensions fun _ _ _ _ _ X Om _ k => ∀ N N' T (Φ : ExtendedMatrixFamily X k → Om) Φx (l : List (P X.kb X.L × ℤ)) u, IsPullbackDivisor X N N' → IsProductOfLocalFunctions X N T Φ Φx → (∀ a ∈ l, a.2 ≠ 0 ∧ ¬ liesOverSet X T a.1) → IsAdelicFamily u →
  (∀ h, IsInPrincipalCongruenceLevel N' h → kr l Φ (h * u) = kr l Φ u ∧ kr l Φ (u * h) = kr l Φ u) ∧ (∀ l', l.Perm l' → kr l' Φ u = kr l Φ u) ∧ (∀ V j, j ≠ 0 → ¬ liesOverSet X T V → kr ((V, j) :: l) Φ u = hk V (-j) (kr l Φ) u) ∧
  ∀ g, IsAdelicFamily g → {δ : G X k | kr l Φ (g⁻¹ * cst δ * u) ≠ 0}.Finite
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
