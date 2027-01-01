import ArtinConjecture.GaloisFields.Statements.MainTheorems.Implications
import ForMathlib.Compatibility.MemLp
open NumberField IsDedekindDomain Polynomial
open scoped Pointwise
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.AlgebraicClosurePlaces
open LocalCorrespondence LocalCorrespondence.LF
variable {F : Type} [Field F] [NumberField F]
abbrev FieldAlgebraicClosure (F : Type) [Field F] := AlgebraicClosure F
theorem nmul {x : LF} (a b : x.Kb) : spectralNorm x.K x.Kb (a * b) =
    spectralNorm x.K x.Kb a * spectralNorm x.K x.Kb b := map_mul (spectralMulAlgNorm x.K x.Kb) a b
theorem spectralNorm_add_le_max₂ {x : LF} (a b : x.Kb) : spectralNorm x.K x.Kb (a + b) ≤
    max (spectralNorm x.K x.Kb a) (spectralNorm x.K x.Kb b) := isNonarchimedean_spectralNorm a b
theorem spectralNorm_le_one_of_isIntegral₂ {x : LF} {a : x.Kb} (h : IsIntegral ℤ a) : spectralNorm x.K x.Kb a ≤ 1 := by
  let : NormedField x.Kb := spectralNorm.normedField x.K x.Kb
  have : IsUltrametricDist x.Kb :=
    IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm isNonarchimedean_spectralNorm
  let v : Valuation x.Kb NNReal := NormedField.valuation
  have hv : v.Integers v.valuationSubring := Valuation.valuationSubring.integers _
  exact hv.mem_of_integral h.tower_top

variable {v : RamanujanSelberg.Pl F}
def Lies (ι : FieldAlgebraicClosure F →+* (lf v).Kb) : Prop :=
  ∀ a : F, ι (algebraMap F _ a) = algebraMap (lf v).K _ (algebraMap F _ a)
theorem nO (ι : FieldAlgebraicClosure F →+* (lf v).Kb) (z : 𝓞 (FieldAlgebraicClosure F)) : spectralNorm (lf v).K (lf v).Kb (ι z) ≤ 1 :=
  spectralNorm_le_one_of_isIntegral₂ (by convert map_isIntegral_int ι (RingOfIntegers.isIntegral_coe z) <;> first | rfl | exact Subsingleton.elim _ _)
def ix (ι : FieldAlgebraicClosure F →+* (lf v).Kb) : Ideal (𝓞 (FieldAlgebraicClosure F)) where
  carrier := {z | spectralNorm (lf v).K (lf v).Kb (ι z) < 1}
  add_mem' {a b} ha hb := by
    show spectralNorm _ _ (ι ((a + b : 𝓞 (FieldAlgebraicClosure F)) : FieldAlgebraicClosure F)) < 1
    rw [show ((a + b : 𝓞 (FieldAlgebraicClosure F)) : FieldAlgebraicClosure F) = a + b from rfl, map_add]
    exact (spectralNorm_add_le_max₂ _ _).trans_lt (max_lt ha hb)
  zero_mem' := by simp [spectralNorm_zero]
  smul_mem' c a ha := by
    show spectralNorm _ _ (ι ((c • a : 𝓞 (FieldAlgebraicClosure F)) : FieldAlgebraicClosure F)) < 1
    rw [show ((c • a : 𝓞 (FieldAlgebraicClosure F)) : FieldAlgebraicClosure F) = c * a from rfl, map_mul, nmul]
    exact (mul_le_of_le_one_left (spectralNorm_nonneg _) (nO ι c)).trans_lt ha
end ArtinGaloisProofs.AlgebraicClosurePlaces
end
