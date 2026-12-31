import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.SpectralSide.Phase.Whittaker
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Hecke.Sublattices
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Spherical.Pieri
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Statement.LFunctionHypotheses
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Statement.LFunctionHypotheses

noncomputable section
namespace AutomorphicGLn.Family.Spectral.Phase
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic AutomorphicGLn.Converse NumberField MeasureTheory ComplexConjugate

variable {k : Type} [Field k] [NumberField k] {n p₀ q : ℕ} {ψ : AddChar (Adele k) Circle}
  [IsImaginaryQuadratic k] {F : Forms k} {V : ∀ n, F.Form → Submodule ℂ (G k n → ℂ)} {σ : F.Form}
  {T : Finset (Option (Place k))} {𝒲 : Option (Place k) → Submodule ℂ (G k n → ℂ)} {W : Option (Place k) → G k n → ℂ}
  {φ Φ f : G k n → ℂ} {a : G k n} {v : Option (Place k)}
open scoped Pointwise

variable (p₀ q ψ F V σ T 𝒲) in
structure Setting : Prop where
  char : IsChar p₀ ψ
  three_le : 3 ≤ n
  meaning : Meaning F V n σ
  cusp : ∀ φ ∈ V n σ, φ ∈ cusp k n
  model : IsModel F V ψ T σ 𝒲
  outside : IsUnramifiedOutside ψ T
  level (v : Place k) : some v ∉ T ∨ bar v = v → ¬below v ∣ p₀ ^ 2 * q

namespace Setting
variable (S : Setting p₀ q ψ F V σ T 𝒲)
include S
open Classical

omit [IsImaginaryQuadratic k] in
theorem loc : ∀ v ∈ T, ∀ W ∈ 𝒲 v, IsLocal v W := fun v hv W hW => (S.model.mem v hv W hW).2.1

omit [IsImaginaryQuadratic k] in
theorem fixed {U : Set (Place k)} {U'} (h : φ ∈ eqv ψ p₀ q U') (hU : ∀ v ∈ U, some v ∉ T ∨ bar v = v) (sub : some '' U ⊆ U') :
    Fixed (congruence n U 0) φ := fun a ha g => by
  obtain ⟨mem, one⟩ := mem_iwahori_of_mem_principalCongruenceAdelic S.char S.three_le (Cong_le_principalCongruenceAdelic (fun v hv => S.level v (hU v hv)) ha)
  rw [h a mem (At_mono sub ha.1), one, one_mul]

end Setting

end AutomorphicGLn.Family.Spectral.Phase
