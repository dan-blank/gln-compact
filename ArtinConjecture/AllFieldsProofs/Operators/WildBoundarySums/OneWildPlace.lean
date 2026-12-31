import ArtinConjecture.AllFields.EveryField.Operators.TestVectors.PartialKernel.TensorAction
import ArtinConjecture.AllFieldsProofs.Operators.BoundaryMeasure.FormalSumRules
import ArtinConjecture.AllFieldsProofs.Operators.BoundaryMeasure.Measure
import ArtinConjecture.AllFields.EveryField.Operators.Local
set_option autoImplicit false
noncomputable section
open scoped Classical
open Filter Topology Function IsLocalRing
namespace ArtinAllFieldsProofs.WildPlaceContraction
open ArtinAllFields.EF.Op
open ArtinSoluble.C.Rec (Pole)
open ArtinSoluble.L.Loc (Curve Model Z2)
open scoped Weak

theorem det_rad {B : Type} [CommRing B] {a b : ℕ} (m : Matrix (Fin a) (Fin b) B) : (rad m).det = 1 := by
  ext; simp [rad, tri, blk]

variable {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {L : ArtinSoluble.L.PField p} [FiniteDimensional ℚ_[p] L]
  (F : Model 𝔈 L) (s : Bool) {a b : ℕ} [NeZero a] [NeZero b]

theorem summable_term (e : Pole p (F.Idx (a + b)) → Witt p) {t t'} (ht : IsTerm F s t t') :
    Summable fun α => (e α : ℂ_[p]) * t α := by
  obtain ⟨T, -, -, -, -, -, rfl, -⟩ := ht
  refine NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (squeeze_zero_norm (fun α => (norm_mul_le _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (WittRing.norm_le _))) ((tendsto_norm_zero (E := ℂ_[p])).comp ?_))
  exact ArtinSoluble.C.Rec.M.tendsto _

variable {G : Type} [CommGroup G] [TopologicalSpace G] [ArtinSoluble.IsFiniteZpModule p G] {E : ArtinSoluble.L.Edge p G} (S : ArtinSoluble.L.Vec.Site L E)
  (Λ : Type) [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [ArtinSoluble.PComplete p Λ]
  [Algebra (Z2 p) Λ] [Algebra (Witt p) Λ] [Agree p Λ] {k : Type} [Field k] [NumberField k] (Q : ArtinSoluble.L.Op.Quad p k 𝔈)
  (root : ∃ ζ : L, IsPrimitiveRoot ζ p)
include Q root

end ArtinAllFieldsProofs.WildPlaceContraction
