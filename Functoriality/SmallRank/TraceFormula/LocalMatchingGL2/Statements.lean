import Functoriality.SmallRank.Statements.UnitaryShimura.ShimuraVariety
import Functoriality.SmallRank.TraceFormula.OrdinaryFixedPoints.DefiniteGroupStatements
import Functoriality.SmallRank.Statements.SimpleTraceFormula.SmoothRepresentations
import Functoriality.SmallRank.ClassFieldTheory.HasseNorm.UnramifiedInvolution
import Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.UnitaryGroupDefs
section
open scoped Classical
open MulAction Matrix Polynomial
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open DefiniteUnitaryGroup (Match reducedNorm₂)
noncomputable section
namespace HilbertGaloisRepresentation
section
variable {F : Type} [Field F] [NumberField F] (v : Pl F) (D : Type) [Ring D] [Algebra (Fv F v) D]
def IwahoriGL2 : Subgroup (GLv (Fin 2) v) := Subgroup.closure {g | g ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin 2) ∧ ‖g.val 1 0‖ < 1}
variable {v D} [Module.Free (Fv F v) D] [Module.Finite (Fv F v) D] [TopologicalSpace D]
end
end HilbertGaloisRepresentation
end
end
section
open scoped Classical
open MulAction
noncomputable section
namespace HilbertGaloisRepresentation
section
variable {Γ : Type} [Group Γ] {K : Subgroup Γ} {p : Γ} {W : Set Γ} {M : Type}
structure Fd (K : Subgroup Γ) (p : Γ) (W : Set Γ) : Prop where
  cen : ∀ g, p * g = g * p
  ex : ∀ x, ∃! k : ℤ, p ^ k * x ∈ W
  rk : ∀ a ∈ K, ∀ g, g * a ∈ W ↔ g ∈ W
def Inv (K : Subgroup Γ) (p : Γ) (τ : Γ → M) : Prop := (∀ g, ∀ a ∈ K, τ (g * a) = τ g) ∧ ∀ g, τ (p * g) = τ g
section ow
variable {u b : Γ} {n : ℕ}
theorem Fd.act (h : Fd K p W) (hb : b ∈ K) (bc : ∀ g, b * g = g * b) (hu : u = p ^ n * b) (m : ℤ) (x : Γ) :
    ((u ^ m * x : Γ) : Γ ⧸ K) = ((p ^ ((n : ℤ) * m) * x : Γ) : Γ ⧸ K) := by
  have c : Commute (p ^ n) b := ((show Commute p b from h.cen b).pow_left n)
  have e : u ^ m = p ^ ((n : ℤ) * m) * b ^ m := by
    rw [hu, c.mul_zpow, zpow_mul, zpow_natCast]
  have c2 : b ^ m * x = x * b ^ m := Commute.zpow_left (show Commute b x from bc x) m
  rw [eq_comm, QuotientGroup.eq, e, mul_assoc, c2,
    show (p ^ ((n : ℤ) * m) * x)⁻¹ * (p ^ ((n : ℤ) * m) * (x * b ^ m)) = b ^ m by group]
  exact zpow_mem hb m
end ow
end
end HilbertGaloisRepresentation
end
end
section
open scoped NumberField ComplexOrder
open IsDedekindDomain NumberField AutomorphyLiftingStatement WithZero DefiniteUnitaryGroup Polynomial
noncomputable section
namespace HilbertGaloisRepresentation.TwoByTwoMatrixLemmas
variable {K : Type} [Field K] [NumberField K] [IsCMField K]

def P (t n : K) : K[X] := X ^ 2 - C t * X + C n

lemma P_monic (t n : K) : (P t n).Monic := by
  rw [P]; monicity!

section L
variable (t n : K) [Fact (Irreducible (P t n))]

abbrev LL : Type := AdjoinRoot (P t n)
abbrev rt : LL t n := AdjoinRoot.root (P t n)
instance fdL : FiniteDimensional K (LL t n) := (AdjoinRoot.powerBasis (P_monic t n).ne_zero).finite
instance nfL : NumberField (LL t n) := NumberField.of_module_finite K (LL t n)

variable {t n}
end L
end HilbertGaloisRepresentation.TwoByTwoMatrixLemmas
end
end
