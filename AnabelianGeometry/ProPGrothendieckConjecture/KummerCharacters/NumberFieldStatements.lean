import AnabelianGeometry.ProPGrothendieckConjecture.KummerCharacters.LogarithmMatrixZeroBlocks
import AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.MarkedExtensions
import AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.FunctionFields

noncomputable section
namespace ProPGrothendieck.KummerCharacters₂
open Multiplicative NumberField ProPGrothendieck.MeasureValuedCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open AbsoluteGrothendieck.SecondMomentDistributions (ProP)
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights (MarkSys)
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂ Eps)
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.GenusZeroProLGluing (IsEmbeddingOverBase)
open AbsoluteGrothendieck.ThricePuncturedLine (G1E IsProLTripodExtension)
open scoped Pointwise
structure MovingCuspActionData (p : ℕ) [Fact p.Prime] (Ω P : Type) [Field Ω] [Algebra ℚ Ω] [Group P] [TopologicalSpace P] where
  (E P₁ E₁ : Type)
  [i1 : Group E] [i2 : TopologicalSpace E] [i3 : Pf E] [i4 : Group P₁] [i5 : TopologicalSpace P₁] [i6 : Pf P₁] [i7 : Group E₁] [i8 : TopologicalSpace E₁] [i9 : Pf E₁]
  M : CuspidalExtension.Mx (cy p ℚ Ω) 0 3 P E
  U : CuspidalExtension.AddedCusp M (MonoidHom.id E) P₁ E₁
  A : FreePair₂ p P
  ρ : (Ω ≃ₐ[ℚ] Ω) → MulAut P
  f : (Ω ≃ₐ[ℚ] Ω) → P
  μ : List (Fin 2) → P → ℚ_[p]
  hx : A.x = M.S.c 0
  hy : A.y = M.S.c 1
  ac : A.IsNormalisedAction₂ ⊤ ρ
  bl : ∀ g, A.IsNormalisedAutomorphism (ρ g, cy p ℚ Ω g) (f g)
  out : ∀ g, ∃ e, M.π e = g ∧ ∀ r, e * M.j r * e⁻¹ = M.j (ρ g r)
  wt : A.HasCarryWeights ρ
  mg : IsExponentialMagnusExpansion ![A.x (ofAdd 1), A.y (ofAdd 1)] μ
  ka : OddWeightCharactersNonzero fun i g => μ (xy (2 * i + 3)) (f g)
attribute [instance] MovingCuspActionData.i1 MovingCuspActionData.i2 MovingCuspActionData.i3 MovingCuspActionData.i4 MovingCuspActionData.i5 MovingCuspActionData.i6 MovingCuspActionData.i7 MovingCuspActionData.i8 MovingCuspActionData.i9
section
variable {p : ℕ} [Fact p.Prime] {Ω P : Type} [Field Ω] [Algebra ℚ Ω] [Group P] [TopologicalSpace P] (T : MovingCuspActionData p Ω P)
def MovingCuspActionData.Z (b : MulAut P × ℤ_[p]ˣ) : Prop := IsConj (T.M.S.c 2 (ofAdd (b.2 : ℤ_[p]))) (b.1 (T.M.S.c 2 (ofAdd 1)))
variable {K E : Type} [Field K] [Algebra ℚ K] [Algebra K Ω] [IsScalarTower ℚ K Ω] [Group E] [TopologicalSpace E] {s : (Ω ≃ₐ[K] Ω) →* Equiv.Perm (Fin (1 + 2))}
end
variable (l : ℕ) [Fact l.Prime]
end ProPGrothendieck.KummerCharacters₂
