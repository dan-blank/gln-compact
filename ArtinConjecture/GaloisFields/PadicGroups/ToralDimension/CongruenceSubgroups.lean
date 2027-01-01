import ArtinConjecture.GaloisFields.Families.Statements.Defs
import ArtinConjecture.GaloisFields.Statements.CochainOperators.WeylModuleLattices
import ArtinConjecture.GaloisFields.Statements.CuspidalCohomology.Basic
import ArtinConjecture.GaloisFields.Statements.CuspidalCohomology.HeckeModuleForm
import ArtinConjecture.GaloisFields.Statements.AutomorphicHypotheses.Basic
import ArtinConjecture.GaloisFields.Statements.CuspidalCohomology.BottomDegree
import ArtinConjecture.GaloisFields.Families.Statements.BaseChangeAndAxis
import ArtinConjecture.GaloisFields.LFunctions.GodementJacquet.ZetaIntegralGL1
set_option autoImplicit false
open Matrix LocalCorrespondence IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.PrincipalSeriesFixedDimension
variable {x : LocalCorrespondence.LF} {n : ℕ}

abbrev EntriesValuationLe (γ : WithZero (Multiplicative ℤ)) (A : Matrix (Fin n) (Fin n) x.K) : Prop := ∀ i j, Valued.v (A i j) ≤ γ

theorem EntriesValuationLe.add {γ} {A B : Matrix (Fin n) (Fin n) x.K} (hA : EntriesValuationLe γ A) (hB : EntriesValuationLe γ B) : EntriesValuationLe γ (A + B) := fun i j =>
  (Valued.v.map_add _ _).trans (max_le (hA i j) (hB i j))

theorem EntriesValuationLe.neg {γ} {A : Matrix (Fin n) (Fin n) x.K} (hA : EntriesValuationLe γ A) : EntriesValuationLe γ (-A) := fun i j => by
  rw [Matrix.neg_apply, Valuation.map_neg]; exact hA i j

theorem EntriesValuationLe.one : EntriesValuationLe 1 (1 : Matrix (Fin n) (Fin n) x.K) := fun i j => by
  rw [Matrix.one_apply]; split_ifs
  · rw [map_one]
  · rw [map_zero]; exact zero_le

theorem mem_maximalCompact_iff_entriesValuationLe {g : x.G n} : g ∈ RamanujanSelberg.KO x.v n ↔ EntriesValuationLe 1 g.val ∧ EntriesValuationLe 1 g⁻¹.val := by
  constructor
  · rintro ⟨h, rfl⟩
    refine ⟨fun i j => (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1 (h.val i j).2, fun i j => ?_⟩
    rw [← map_inv]
    exact (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1 ((h⁻¹).val i j).2
  · rintro ⟨a, b⟩
    let A : Matrix (Fin n) (Fin n) (x.v.adicCompletionIntegers x.F) :=
      of fun i j => ⟨g.val i j, (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).2 (a i j)⟩
    let B : Matrix (Fin n) (Fin n) (x.v.adicCompletionIntegers x.F) :=
      of fun i j => ⟨(g⁻¹).val i j, (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).2 (b i j)⟩
    have hA : A.map (x.v.adicCompletionIntegers x.F).subtype = g.val := rfl
    have hB : B.map (x.v.adicCompletionIntegers x.F).subtype = (g⁻¹).val := rfl
    have inj : Function.Injective fun M : Matrix (Fin n) (Fin n) (x.v.adicCompletionIntegers x.F) =>
        M.map (x.v.adicCompletionIntegers x.F).subtype := Matrix.map_injective Subtype.val_injective
    refine ⟨⟨A, B, inj ?_, inj ?_⟩, Units.ext rfl⟩
    · show (A * B).map _ = (1 : Matrix _ _ _).map _
      rw [Matrix.map_mul, hA, hB, Units.mul_inv, Matrix.map_one _ (map_zero _) (map_one _)]
    · show (B * A).map _ = (1 : Matrix _ _ _).map _
      rw [Matrix.map_mul, hA, hB, Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _)]

end ArtinGaloisProofs.PrincipalSeriesFixedDimension
