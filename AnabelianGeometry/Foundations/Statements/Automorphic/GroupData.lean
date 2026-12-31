import Mathlib
import AnabelianGeometry.Foundations.PadicHodgeTheory.HodgeTate.MainStatement
import AnabelianGeometry.Foundations.GaloisRepresentations.CompatibleSystems.NarrowClasses
import AnabelianGeometry.Foundations.Statements.Automorphic.SteinbergGerm
import AnabelianGeometry.Foundations.Statements.Automorphic.EmbeddingHasseTheta
noncomputable section
open Classical NumberField Matrix
namespace PadicSections.G.CuspFormModules
open RealQuadraticModularity (Fx Qb)
open QuaternionEmbeddingHasseTheta (FiniteAdeles₁₀ IntegralFiniteAdeles₇ up ih IsCyclicStep₂ IsBaseChangeOfHeckeRoots)
open CompatibleSystemConstruction (FinitePrime₆ od)
section A
variable {F : Type} [Field F] [NumberField F]
abbrev AdelicGLTwo₃ (F : Type) [Field F] := GL (Fin 2) (FiniteAdeles₁₀ F)
def mk (A : Matrix (Fin 2) (Fin 2) (FiniteAdeles₁₀ F)) : AdelicGLTwo₃ F := if h : IsUnit A then h.unit else 1
def an (y : FiniteAdeles₁₀ F) : AdelicGLTwo₃ F := mk !![y, 0; 0, 1]
def MemPrincipalCongruenceGLTwo (N : ℕ) (g : AdelicGLTwo₃ F) : Prop := (∀ i j, (g.1 - 1) i j ∈ ih (Ideal.span {(N : 𝓞 F)})) ∧ ∀ i j, (g⁻¹).1 i j ∈ IntegralFiniteAdeles₇ F
def ev (𝔭 : FinitePrime₆ F) : FiniteAdeles₁₀ F := epsilon fun e => e * e = e ∧ ∀ 𝔮 : FinitePrime₆ F, e - (if 𝔮 = 𝔭 then 1 else 0) ∈ ih 𝔮.asIdeal
def lo (𝔭 : FinitePrime₆ F) (g : Sk.G F) : AdelicGLTwo₃ F := mk (1 + ev 𝔭 • (g.1.map (algebraMap F _) - 1))
end A
structure Au (F : Type) [Field F] [NumberField F] (V : HilbertQuasimodularForms.T F → ℤ) (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X] where
  ρ : AdelicGLTwo₃ F →* (X ≃ₗᵢ[ℂ] X)
  la : X →ₗ[ℂ] ℂ
  cl : X →ₗ[ℂ] ((HilbertQuasimodularForms.T F → ℂ) → ℂ)
  sm : (∀ x, ∃ N ≠ 0, ∀ g, MemPrincipalCongruenceGLTwo N g → ρ g x = x) ∧ ∀ N ≠ 0, ∃ T : Finset X, ∀ x, (∀ g, MemPrincipalCongruenceGLTwo N g → ρ g x = x) → x ∈ Submodule.span ℂ (T : Set X)
  ex : ∀ x, CompatibleSystemConstruction.Bd V (cl x) ∧ ((∀ g, la (ρ g x) = 0) → x = 0) ∧ (∀ z ∈ HilbertQuasimodularForms.UpperHalfPlaneProduct F,
    HasSum (fun ξ : F => if HilbertQuasimodularForms.IsTotallyPositiveElement ξ then Cv.hp V 0 ξ * la (ρ (an (algebraMap F _ ξ)) x) * HilbertQuasimodularForms.eF ξ z else 0) (cl x z)) ∧
    ∀ γ : SpecialLinearGroup (Fin 2) F, (HilbertQuasimodularForms.UpperHalfPlaneProduct F).EqOn (cl (ρ (mk (γ.1.map (algebraMap F _))) x)) (HilbertQuasimodularForms.sl γ⁻¹ V (cl x))
end PadicSections.G.CuspFormModules
