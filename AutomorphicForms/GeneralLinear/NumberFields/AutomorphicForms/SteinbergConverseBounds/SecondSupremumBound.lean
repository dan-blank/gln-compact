import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.Basic
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverseBounds.SecondSupremumPart03
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodZetaIntegrals.ContourShift
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodZetaIntegrals.BoundAtInfinity
import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodZetaIntegrals.FinitePlaceBound

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Topology
open scoped Classical ComplexConjugate Pointwise ENNReal NNReal ContDiff

noncomputable section
namespace GeneralLinearForms.Steinberg
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions
open RamanujanBound.Change (detPos detPos_mul continuous_detPos)
namespace SecondSupremumBound
variable {k : Type} [Field k] [NumberField k] {m : ℕ}
theorem isOff (S : Finset (Pl k)) : IsOff S (off (m := m) S) := ⟨Base.cont_off S, Base.infiniteComponent_off S, Base.localComponent_off S⟩
theorem lastRow_eq_row {R : Type} [CommRing R] (x : GL (Fin m) R) {l : Fin m} (h : l.val + 1 = m) : lastRow₄ x = x.val l :=
  (Finset.sum_eq_single (s := Finset.univ) (f := fun a : Fin m => if a.val + 1 = m then x.val a else 0) l
    (fun a _ e => ite_eq_right fun d => e (Fin.ext (by omega))) (by simp)).trans (ite_eq_left h)
end SecondSupremumBound

end GeneralLinearForms.Steinberg
