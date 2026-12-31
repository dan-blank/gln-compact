import Functoriality.SmallRank.Statements.MaassForms.HypothesesAndModel
open NumberField IsDedekindDomain UpperHalfPlane Matrix MeasureTheory
open scoped MatrixGroups ContDiff
set_option linter.unusedSectionVars false
noncomputable section
namespace MaassForm
open SymplecticTransfer AdelicSymplecticBasics
section glob
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)}
abbrev AdelicGL2NormOne (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (S0 : Finset (Pl F)) := G1 F S0 (Fin 2)
def IsBoundedCuspFormGL2 (φ : AdelicGL2NormOne F S0 → ℂ) : Prop := Continuous φ ∧ (∃ M, ∀ y, ‖φ y‖ ≤ M) ∧
  (∀ γ ∈ (ΓL F S0 _).subgroupOf (AdelicGL2NormOne F S0), ∀ y, φ (γ * y) = φ y) ∧
  Cuspidal ((ΓL F S0 _).subgroupOf _) (𝒩L F S0 _) φ
variable (F S0)
variable {F S0}
def IsRealPlaceLift (h : SL(2, ℝ)) (y : AdelicGL2NormOne F S0) : Prop := y.1.2 = 1 ∧
  ∀ i j, y.1.1.val i j = (fun _ => h i j, (1 : Matrix (Fin 2) (Fin 2) _) i j)
def IsWeightZeroEigenfunction (lam : ℂ) (φ : AdelicGL2NormOne F S0 → ℂ) : Prop := ∀ g, ∃ f : ℍ → ℂ,
  ContDiffOn ℝ ∞ (f ∘ ofComplex) {z | 0 < z.im} ∧ (∀ z, hyperbolicLaplacian f z = lam * f z) ∧
  ∀ h y, IsRealPlaceLift h y → φ (g * y) = f (h • UpperHalfPlane.I)
end glob

end MaassForm
