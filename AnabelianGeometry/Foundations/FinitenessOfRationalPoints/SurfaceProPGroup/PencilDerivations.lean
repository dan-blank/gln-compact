import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.SurfaceProPGroup.PadicApproximation
import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.SurfaceProPGroup.ConjugationGeneratorsStatement

set_option linter.unusedSectionVars false

open Matrix

namespace PadicSections
namespace B
namespace DeviationSymbols

structure GeneratorWordData {p : ℕ} [Fact p.Prime] {w r : ℕ} (Λ : WeightedWordData p w) {F : Type} [Group F]
    [TopologicalSpace F] (Φ : WordSymbolFiltration Λ r F) (v j : ℕ) where
  gen : Λ.E → F
  der : Matrix Λ.E Λ.E ℤ → WordCombination₃ Λ.E →+ WordCombination₃ Λ.E
  hsgen : ∀ a, Φ.sg w (gen a) = Finsupp.single [a] 1
  der_single : ∀ M a, der M (Finsupp.single [a] 1) = ∑ b, Finsupp.single [b] (M b a)
  der_mem_fil : ∀ M n, ∀ f ∈ Fil p Λ.wt n, der M f ∈ Fil p Λ.wt n
  der_homog : ∀ M d f, Homog d f → Homog d (der M f)
  der_add_matrix : ∀ M M' f, der (M + M') f = der M f + der M' f
  der_smul_matrix : ∀ (c : ℤ) M f, der (c • M) f = c • der M f
  hwt : ∀ a, Λ.wt a = w
  hact : ActCl Φ gen der
  hr : r ≤ v
  hv : v = w + j

section Grp
variable {p : ℕ} [Fact p.Prime] {w r : ℕ} {Λ : WeightedWordData p w} {F : Type} [Group F]
  [TopologicalSpace F] {Φ : WordSymbolFiltration Λ r F} {v j : ℕ} (D : GeneratorWordData Λ Φ v j)
  {Γ : Type} [Group Γ] (α : Γ →* MulAut F) (hαc : ∀ γ, Continuous (α γ))
  (A0 A1 : Matrix Λ.E Λ.E ℤ)

def Mx (a : Fin 2 → ℤ) : Matrix Λ.E Λ.E ℤ := a 0 • A0 + a 1 • A1

end Grp

end DeviationSymbols
end B
end PadicSections
