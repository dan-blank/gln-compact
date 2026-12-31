import Reciprocity.RegularWeight.PadicHodgeTheory.RefinedPoints.Statements
import Reciprocity.RegularWeight.PadicHodgeTheory.SemistablePeriods.Defs
import Reciprocity.RegularWeight.PadicHodgeTheory.TangentBound.Statements
section

open scoped Matrix Classical
open PadicHodge

namespace PeriodModule
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def WSt : Prop := ∀ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] (H : Subgroup (Γ p)) (m g f : ℕ) (i : Fin (m + 1))
  (ρ : Γ p → GL (Fin m) (PadicHodge.OE E)) (η : Γ p → (PadicHodge.OE E)ˣ) (a : Fin (m + 1) → Qp p) (wt : Γ p → Fin m → ℤ)
  (ew : Γ p → ℤ) (k : Sg E → ℕ), Big H E → Rp H (fun h => (ρ h).val) → RDx H f → SemistableCompatibility.IsSemistableWithWeilDeligneFlag H f (toL ρ) a → a 0 = 1 →
  Classicality.IsCrystallineCharacter H f η (a i) ew → (∀ δ, PhiModuleTheory.T.DBs (toL ρ) δ (wt δ)) →
  (∀ δ σ (s : Sub m i.val), Cmp δ σ → (k σ : ℤ) ≤ g + ∑ l ∈ s.1, wt δ l - ew δ) →
  HasPer H (twistedExteriorPower₂ i.val (fun h => (ρ h).val) η) (AlgHom.id ℤ_[p] (PadicHodge.OE E)) g k

end
end PeriodModule
end
