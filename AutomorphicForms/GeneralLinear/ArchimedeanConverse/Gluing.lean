import AutomorphicForms.GeneralLinear.EigenvectorFromZeros.Defs

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.EigenvectorFromZeros

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

def cv (u : Pl k) (x : k) : u.adicCompletion k := pv u (algebraMap k (Ad k) x)
def IsLastRowContentOff (T : Finset (Pl k)) (y : G k n) (z : (Ad k)ˣ) : Prop := ∀ u ∉ T, ‖lastRow₄ (gv u y)‖ = ‖pv u z.val‖
def G1 (T : Finset (Pl k)) (M : (Ad k)ˣ) (A : G k n → ℂ) : Prop := ∀ (γ : GL (Fin n) k) y z, Cong T (M ^ 2) (rat γ) → IsLastRowContentOff T y z → IsLastRowContentOff T (rat γ * y) z →
  A (rat γ * y) = A y

def St_blk : Prop := ∀ (R : Type) [CommRing R] (m : ℕ) (h : GL (Fin m) R) (r b : Fin m → R),
  row r * up m.le_succ h = up m.le_succ h * row (r ᵥ* h.val) ∧ (RankinSelbergDefinitions.col m b : GL (Fin (m + 1)) R) * up m.le_succ h = up m.le_succ h * RankinSelbergDefinitions.col m (h⁻¹.val *ᵥ b) ∧
  (row r)⁻¹ = row (-r) ∧ (RankinSelbergDefinitions.col m b : GL (Fin (m + 1)) R)⁻¹ = RankinSelbergDefinitions.col m (-b) ∧ IsUnipotentFromRow m (RankinSelbergDefinitions.col m b : GL (Fin (m + 1)) R) ∧ (∀ x : GL (Fin (m + 1)) R, lastRow₄ (RankinSelbergDefinitions.col m b * x) = lastRow₄ x) ∧
  ∀ x y : GL (Fin (m + 1)) R, lastRow₄ (x * y) = lastRow₄ x ᵥ* y.val
end GeneralLinearForms.ArchimedeanConverse
