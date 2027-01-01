import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.WhittakerBounds.RootExchangeBounds

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Growth
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Proofs₂ GeneralLinearForms.Main.Top
open GeneralLinearForms.ConverseTheoremPreliminaries (nm)
namespace RootExchange₄
variable {k : Type} [Field k] [NumberField k] {M n q : ℕ} {E : ℕ → ℕ → Prop} {Φ : G k M → ℂ} {u u' : G k M}

def IsIdentityOutsideRows (n q : ℕ) (u : G k M) : Prop := HasEntriesSupportedIn (fun a _ => n ≤ a ∧ a < q) (u.val - 1)
theorem supported_top (Z : Matrix (Fin M) (Fin M) (Ad k)) : HasEntriesSupportedIn (fun _ _ => True) Z := fun _ _ h => absurd trivial h
theorem IsIdentityOutsideRows.mul (h : IsIdentityOutsideRows n q u) (h' : IsIdentityOutsideRows n q u') : IsIdentityOutsideRows n q (u * u') := by
  rw [IsIdentityOutsideRows, Units.val_mul, show u.val * u'.val - 1 = (u.val - 1) * u'.val + (u'.val - 1) by rw [sub_mul]; simp]
  exact (HasEntriesSupportedIn.mul h (supported_top _) fun _ _ _ e _ => e).add h'
theorem continuous_el_mask (e : IsSquareZeroPattern E) : Continuous fun x => (el (maskedMatrix E x) : G k M) := continuous_onePlus continuous_mask e (supported_mask E)
variable [AdeleTopologyProperties k]
def Lo (E : ℕ → ℕ → Prop) (Φ : G k M → ℂ) (g : G k M) : ℂ := avg fun x => Φ (el (maskedMatrix E x) * g)

variable {a b : Fin M} (c : Continuous Φ) (hq : n ≤ a.val) (hb : b.val = a.val + 1) (h : IsInvariantRationalUnipotentFromRow (a.val + 1) Φ)
include h
include c hq
include hb
end RootExchange₄
end GeneralLinearForms.Growth
