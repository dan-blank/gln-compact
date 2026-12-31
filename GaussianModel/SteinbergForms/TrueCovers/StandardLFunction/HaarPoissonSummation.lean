import GaussianModel.Ramanujan.BaseChange.ConstantTerm.Modulus
import GaussianModel.SteinbergRankThree.ArithmeticGroup.Lattice.HaarMeasure
import GaussianModel.RankTwo.Automorphic.Measure.Poisson.SummationFormula

noncomputable section
namespace SteinbergForms.Actual.Linear
open NumberField GaussianFoundations.Ideles Function
open MeasureTheory hiding integral
open Automorphic.Tate (psi Rapid)
open RamanujanBound.Change (detPos)

class Rank where
  m : ℕ
  F : Type
  [field : Field F]
  [numberField : NumberField F]

export Rank (m F)
export RamanujanBound.Cusp (global)

variable [Rank]

instance instFieldF : Field F := Rank.field
instance : NumberField F := Rank.numberField

abbrev n : ℕ := m + 1
abbrev AdelicMatrices := Matrix (Fin n) (Fin n) (Adele F)
abbrev AdelicMatrixIndex := Fin n × Fin n

def coords : AdelicMatrices ≃L[Adele F] AdelicMatrixIndex → Adele F where
  toFun x p := x p.1 p.2
  invFun y := .of fun i j => y (i, j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := continuous_pi fun _ => continuous_id.matrix_elem ..
  continuous_invFun := continuous_matrix fun _ _ => continuous_apply _

@[simp] theorem coords_symm (y i j) : coords.symm y i j = y (i, j) := rfl

scoped instance (priority := high) : MeasurableSpace AdelicMatrices := borel _
scoped instance (priority := high) : BorelSpace AdelicMatrices := ⟨rfl⟩
scoped instance : MeasureSpace AdelicMatrices := ⟨volume.map coords.symm⟩
scoped instance : (volume : Measure AdelicMatrices).IsAddHaarMeasure :=
  have : (volume : Measure (AdelicMatrixIndex → Adele F)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure fun _ => (volume : Measure (Adele F))
  coords.symm.isAddHaarMeasure_map volume
scoped instance unitsVolume : MeasureSpace AdelicMatricesˣ := ⟨Measure.haar⟩
scoped instance : (volume : Measure AdelicMatricesˣ).IsHaarMeasure := inferInstanceAs (Measure.haar (G := AdelicMatricesˣ)).IsHaarMeasure
scoped instance : (volume : Measure AdelicMatricesˣ).IsMulRightInvariant := inferInstanceAs (Measure.haar (G := AdelicMatricesˣ)).IsMulRightInvariant
scoped instance : (volume : Measure AdelicMatricesˣ).IsInvInvariant := SteinbergRankThree.Haar.isInvInvariant _

abbrev det : AdelicMatricesˣ →* Idele F := Matrix.GeneralLinearGroup.det

theorem continuous_det : Continuous det := Matrix.GeneralLinearGroup.continuous_det
def size : AdelicMatricesˣ →* ℝ := inorm.comp det

theorem size_eq (g) : size g = Real.exp (-detPos g) := inorm_eq_exp _
@[fun_prop] theorem continuous_size : Continuous size := continuous_inorm.comp continuous_det
@[simp] theorem size_global (δ) : size (global δ) = 1 := by simp [size_eq]

variable {Φ : AdelicMatrices → ℂ}

end SteinbergForms.Actual.Linear
