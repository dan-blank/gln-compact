import Mathlib
import AnabelianGeometry.Foundations.Statements.Automorphic.RayCharacter
import AnabelianGeometry.Foundations.Statements.Automorphic.Congruence
import AnabelianGeometry.Foundations.Statements.TraceFunctions.Part02
noncomputable section
open Classical NumberField Matrix
namespace PadicSections.G.ParallelWeightSystems
open PadicSections.G.SectionDatumSenTheory PadicSections.G.HilbertFormsHodgeTate
open RealQuadraticModularity (Fx)
section D
variable {l : ℕ} [Fact l.Prime]
def IsRootSignExtension {F : Type} [Field F] [NumberField F] (j : Qc →+* PadicAlgCl l) (V : HilbertQuasimodularForms.T F → ℤ) (ε : Ideal (𝓞 F) → Qc) : Prop :=
  (∀ 𝔪 𝔫, ε (𝔪 * 𝔫) = ε 𝔪 * ε 𝔫) ∧ (∃ h > 0, ∀ 𝔫 ≠ ⊥, ε 𝔫 ^ h = 1) ∧ ∃ N ≠ 0, ∀ ν (b : Qc), PadicProModularity.IsPositiveOneModInIdeal ⊤ N ν → (b : ℂ) = Cv.hp V 2 ν →
    ε (Ideal.span {ν}) ^ 2 = 1 ∧ ‖j (ε (Ideal.span {ν}) * b) - 1‖ < 1
end D
def E0 : Prop := ∀ (l : ℕ) [Fact l.Prime] (j : Qc →+* PadicAlgCl l) (F : Type) [Field F] [NumberField F] V, l ≠ 2 → IsTotallyReal F → (∃ ε, IsRootSignExtension (F := F) j V ε) ∧
  ∀ ε (F' : Type) [Field F'] [NumberField F'] [Algebra F F'], IsTotallyReal F' → IsRootSignExtension j V ε →
    IsRootSignExtension j (fun τ : HilbertQuasimodularForms.T F' => V (τ.comp (algebraMap F F'))) fun 𝔫 => ε (Ideal.relNorm (𝓞 F) 𝔫)
end PadicSections.G.ParallelWeightSystems
