import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.StatementPart03
import GaussianModel.LanglandsGroup.PrimeLabels.FrobeniusCycles
import GaussianModel.FiniteCovers.Assembly.RealRepresentations

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Steinberg
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Main.Top
open GeneralLinearForms.WhittakerRays (IsUnramifiedCharacterOff)
open GaussianFoundations GaussianFoundations.Integers LanglandsGroupTheory
namespace DeterminantTwistRemoval₂

def twist {Z : GaussianFoundations.Flow} {Γ : Subgroup Z} {m : ℕ} (s : ℂ) (hs : s.re = 0) (ρ : LanglandsGroupStatements.Param Γ m) : LanglandsGroupStatements.Param Γ m where
  toFun u := ⟨exp (s * Z.pos u) • (ρ u).val, by
    have e : exp (s * Z.pos u) * star (exp (s * Z.pos u)) = 1 := by
      rw [star_def, ← exp_conj, ← exp_add, add_conj]; simp [hs]
    rw [mem_unitaryGroup_iff, star_smul, smul_mul_smul_comm, e, one_smul]
    exact mem_unitaryGroup_iff.1 (ρ u).2⟩
  map_one' := Subtype.ext (by
    have : Z.pos 1 = 0 := by have := Z.pos_mul 1 1; rw [one_mul] at this; linarith
    simp [this])
  map_mul' u w := Subtype.ext (by
    change exp (s * Z.pos (u.1 * w.1)) • (ρ (u * w)).val = (exp (s * Z.pos u) • (ρ u).val) * (exp (s * Z.pos w) • (ρ w).val)
    rw [smul_mul_smul_comm, ← exp_add, map_mul, Z.pos_mul, ofReal_add, mul_add]; rfl)
  continuous_toFun := Continuous.subtype_mk
    ((continuous_const.mul (continuous_ofReal.comp (Z.continuous_pos.comp continuous_subtype_val))).cexp.smul
      (continuous_subtype_val.comp ρ.continuous_toFun)) _

end DeterminantTwistRemoval₂

end GeneralLinearForms.Steinberg
