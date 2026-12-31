import Mathlib
import AnabelianGeometry.Foundations.TraceFormula.Regulators.GeometricSubgroup
import AnabelianGeometry.Foundations.Statements.Places.Basic
import AnabelianGeometry.Foundations.Statements.KummerTheory.CommonFrobenius
import AnabelianGeometry.Foundations.Statements.ProLTower.MeasuresOnFreeOrbits
import AnabelianGeometry.Foundations.Statements.ProLTower.GenusAtLeastTwo
import AnabelianGeometry.Foundations.Statements.ProLTower.Residues

noncomputable section

namespace PadicSections
namespace G
namespace ProLTower

def Γs (p : ℕ) [Fact p.Prime] (E : IntermediateField (FermatCoverSystems.K0 p) (FermatCoverSystems.Ω0 p)) : Subgroup (FermatCoverSystems.G0 p) where
  carrier := TowerRegulators.Γ p E
  one_mem' := ⟨E.fixingSubgroup.one_mem, fun _ => rfl⟩
  mul_mem' := fun ha hb => ⟨E.fixingSubgroup.mul_mem ha.1 hb.1, fun c => by rw [AlgEquiv.mul_apply, hb.2 c, ha.2 c]⟩
  inv_mem' := fun ha => ⟨E.fixingSubgroup.inv_mem ha.1, fun c => by rw [AlgEquiv.aut_inv]; exact (AlgEquiv.symm_apply_eq _).2 (ha.2 c).symm⟩
end ProLTower
end G
end PadicSections
