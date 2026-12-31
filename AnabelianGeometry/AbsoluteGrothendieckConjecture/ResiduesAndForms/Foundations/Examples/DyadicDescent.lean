import AnabelianGeometry.AbsoluteGrothendieckConjecture.AlgebraLatticeStatements
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CharacteristicPolynomialStatement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.RootClusterSplittingStatement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TateDecompositionStatement

namespace AbsoluteGrothendieck.ResiduesAndForms.C.NondegenerateWitnesses

def orderTwoGroup : Type := ℤˣ

instance : CommGroup orderTwoGroup := inferInstanceAs (CommGroup ℤˣ)
instance : DecidableEq orderTwoGroup := inferInstanceAs (DecidableEq ℤˣ)
instance : Fintype orderTwoGroup := inferInstanceAs (Fintype ℤˣ)

def orderTwoElement : orderTwoGroup := (-1 : ℤˣ)

theorem existsCocycleDescentData_cases (σ : orderTwoGroup) : σ = 1 ∨ σ = orderTwoElement := Int.units_eq_one_or σ

theorem orderTwoElement_ne_one : orderTwoElement ≠ 1 := by
  show (-1 : ℤˣ) ≠ 1
  decide

theorem orderTwoElement_mul_self : orderTwoElement * orderTwoElement = 1 := by
  show (-1 : ℤˣ) * (-1) = 1
  decide

def orderTwoCoordPerm (σ : orderTwoGroup) : Fin 2 → Fin 2 := if σ = 1 then id else Equiv.swap 0 1

theorem orderTwoCoordPerm_mul (σ τ : orderTwoGroup) (i : Fin 2) :
    orderTwoCoordPerm (σ * τ) i = orderTwoCoordPerm τ (orderTwoCoordPerm σ i) := by
  rcases existsCocycleDescentData_cases σ with rfl | rfl <;> rcases existsCocycleDescentData_cases τ with rfl | rfl <;>
    fin_cases i <;> simp [orderTwoCoordPerm, orderTwoElement_mul_self, orderTwoElement_ne_one]

instance existsCocycleDescentData_act : MulSemiringAction orderTwoGroup (Fin 2 → ℚ_[2]) where
  smul σ x := fun i => x (orderTwoCoordPerm σ i)
  one_smul x := funext fun i => congrArg x (by simp [orderTwoCoordPerm])
  mul_smul σ τ x := funext fun i => congrArg x (orderTwoCoordPerm_mul σ τ i)
  smul_zero σ := rfl
  smul_add σ x y := rfl
  smul_one σ := rfl
  smul_mul σ x y := rfl

end AbsoluteGrothendieck.ResiduesAndForms.C.NondegenerateWitnesses
