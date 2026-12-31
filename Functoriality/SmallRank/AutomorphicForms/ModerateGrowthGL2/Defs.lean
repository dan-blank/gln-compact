import Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.Converse
import Functoriality.SmallRank.Statements.RamanujanSelbergGL2.ModerateGrowth
import Functoriality.SmallRank.RealGroups.ArchimedeanWhittaker.Defs
import Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.CuspFormTransport
import Functoriality.SmallRank.AutomorphicForms.AdelicDefinitionsGL2.ClassicalMaassForms
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex
open scoped Classical ComplexConjugate ContDiff Matrix.Norms.Operator
set_option linter.unusedVariables false
noncomputable section
namespace GT
open AutomorphicRepresentationsGL hiding IsCusp
open SymplecticTransfer (rt)
open AdelicSymplecticBasics (Pl Fv)
open RankinSelbergTheory (ArchimedeanGL₃ ArchimedeanMatrixAlgebra₂ GF rI)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (glL)
section
variable {K : Type} [Field K] [NumberField K]
def cv (ν : Measure (ArchimedeanGL₃ K 2)) (a : ArchimedeanMatrixAlgebra₂ K 2 → ℂ) (φ : AdelicGLTwo₄ K → ℂ) (g : AdelicGLTwo₄ K) : ℂ := ∫ x, a (rI x) * φ (g * (x, 1)) ∂ν
structure SmoothingInvariance (φ φ' : AdelicGLTwo₄ K → ℂ) : Prop where
  fin : ∀ (v : Pl K) (ι : Type) [Fintype ι] (c : ι → ℂ) (g : ι → AutomorphicComparison.GLv (Fin 2) v),
    ∑ i, c i • rt (finitePlaceEmbeddingGL v (g i)) φ = 0 → ∑ i, c i • rt (finitePlaceEmbeddingGL v (g i)) φ' = 0
  kR : ∀ w, ∀ k ∈ UnitaryMaximalCompact ℝ (Fin 2), ∀ c : ℂ, (∀ g, φ (g * jR w k) = c * φ g) → ∀ g, φ' (g * jR w k) = c * φ' g
  kC : ∀ w, ∀ k ∈ UnitaryMaximalCompact ℂ (Fin 2), ∀ c : ℂ, (∀ g, φ (g * jC w k) = c * φ g) → ∀ g, φ' (g * jC w k) = c * φ' g
def InheritsInvariantEigenvalues {𝕜 : Type} [RCLike 𝕜] (j : G2 𝕜 →* AdelicGLTwo₄ K) (φ φ' : AdelicGLTwo₄ K → ℂ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (c : ι → ℂ) (X Y : ι → M2 𝕜) (lam : ℂ), AdInv c X Y → ContDiffTwoAlong j φ →
    (∀ g, DD j c X Y φ g = lam * φ g) → ContDiffTwoAlong j φ' ∧ ∀ g, DD j c X Y φ' g = lam * φ' g
end
def Bump : Prop := ∀ (K : Type) [Field K] [NumberField K] (φ : AdelicGLTwo₄ K → ℂ), Continuous φ → φ ≠ 0 →
  ∃ (ν : Measure (ArchimedeanGL₃ K 2)) (a : _), ν.IsHaarMeasure ∧ (glL (RP K) (CP K) 2).Test a ∧ cv ν a φ ≠ 0 ∧ SmoothingInvariance φ (cv ν a φ)
end GT
end
end
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex
open NumberField.InfinitePlace NumberField.InfinitePlace.Completion
open scoped Classical Matrix.Norms.Operator
set_option linter.unusedVariables false
noncomputable section
namespace GT
open AutomorphicRepresentationsGL hiding IsCusp
open RankinSelbergTheory (ArchimedeanGL₃ GF rI)
namespace ModerateCuspFormSmoothing
variable {K : Type} [Field K] [NumberField K] {e : G K ≃ₜ* AdelicGLTwo₄ K}
theorem e_jAf (hE : IsE e) (k : GF K 2) : e (jAf k) = (1, k) :=
  Iso.e_ext hE _ _ (fun w => Iso.map_emb_one _ _ (fun x => map_zero (ringEquivRealOfIsReal w.2)) k)
    (fun w => Iso.map_emb_one _ _ (fun x => map_zero (ringEquivComplexOfIsComplex w.2)) k)
    (Iso.map_emb_self _ _ (fun x => rfl) k)
def lv (φ : G K → ℂ) : Subgroup (GF K 2) where
  carrier := {k | ∀ g, φ (g * jAf k) = φ g}
  one_mem' := fun g => by simp
  mul_mem' := fun {a b} ha hb g => by rw [map_mul, ← mul_assoc, hb, ha]
  inv_mem' := fun {a} ha g => by
    have := ha (g * jAf a⁻¹)
    rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one] at this
    exact this.symm
end ModerateCuspFormSmoothing
end GT
end
end
