import Mathlib
import AnabelianGeometry.Foundations.Adeles.RealPlaces.CongruenceSubgroup
noncomputable section
open Classical Matrix NumberField TensorProduct
namespace PadicSections.G.HilbertFormsSmallSlope
open PadicSections.G.HilbertFormsHodgeTate hiding G1 IsSmallSlopeEigenform HeckeSemisimplicity
open QuaternionEmbeddingHasseTheta (FiniteAdeles₁₀ IntegralFiniteAdeles₇ ih)
open CuspFormModules (AdelicGLTwo₃ Au mk an lo IsRayCharacter₂)
open CompatibleSystemConstruction (FinitePrime₆ od)
section A
variable {F : Type} [Field F] [NumberField F] {l : ℕ} [Fact l.Prime]
def IsLocalComponentEmbedding (j : Qc →+* ℂ_[l]) (t : HilbertQuasimodularForms.T F → FiniteAdeles₁₀ F →+* ℂ_[l]) : Prop := ∀ τ, (∀ (c : F) (b : Qc), (b : ℂ) = (τ c : ℝ) → t τ (algebraMap F _ c) = j b) ∧
  ∀ z, t τ ((1 : F) ⊗ₜ[ℤ] z) = SectionDatumSenTheory.zc (z ⟨l, Fact.out⟩)
def IsRootAndCentralCharacter (j : Qc →+* ℂ_[l]) (t : HilbertQuasimodularForms.T F → FiniteAdeles₁₀ F →+* ℂ_[l]) (V : HilbertQuasimodularForms.T F → ℤ) (M : ℕ) (e : (FiniteAdeles₁₀ F)ˣ →* ℂ_[l]ˣ) (w : (FiniteAdeles₁₀ F)ˣ →* Qcˣ) : Prop := IsLocalComponentEmbedding j t ∧ ∀ y : (FiniteAdeles₁₀ F)ˣ,
  j (w y) * e y ^ 2 = ∏ τ, t τ y ^ (V τ - 2) ∧ (∀ (c : F) (b : Qc), HilbertQuasimodularForms.IsTotallyPositiveElement c → (y : FiniteAdeles₁₀ F) = algebraMap F _ c → (b : ℂ) = Cv.hp V 2 c → (e y : ℂ_[l]) = j b) ∧
  (CuspFormModules.MemPrincipalCongruenceGLTwo M (an (y : FiniteAdeles₁₀ F)) → ‖(e y : ℂ_[l]) - 1‖ < 1) ∧ (CuspFormModules.MemPrincipalCongruenceGLTwo M (an ((y : FiniteAdeles₁₀ F) ^ 2)) → w y = 1)
def K1 (M : ℕ) (g : AdelicGLTwo₃ F) : Prop := CuspFormModules.MemPrincipalCongruenceGLTwo 1 g ∧ ∀ x ∈ [g.1 0 0 - 1, g.1 1 0, g.1 1 1 - 1], x ∈ ih (Ideal.span {(M : 𝓞 F)})
variable {X : Type} [AddCommGroup X] (ρ : AdelicGLTwo₃ F → X → X)
end A
def E1 : Prop := ∀ (l : ℕ) [Fact l.Prime] (j : Qc →+* ℂ_[l]) (F : Type) [Field F] [NumberField F] V, l ≠ 2 → IsTotallyReal F → EvenDegreeTwoPrimesParity (F := F) j V →
  ∃ (t : _) (e : _) (w : _) (M₁ : ℕ), M₁ ≠ 0 ∧ ∀ M, M₁ ∣ M → IsRootAndCentralCharacter j t V M e w ∧
    ∀ (c : F) (z u : (FiniteAdeles₁₀ F)ˣ), CuspFormModules.MemPrincipalCongruenceGLTwo M (an (u : FiniteAdeles₁₀ F)) → algebraMap F _ c = ((z ^ 2 * u : (FiniteAdeles₁₀ F)ˣ) : FiniteAdeles₁₀ F) → IsSquare c
end PadicSections.G.HilbertFormsSmallSlope
