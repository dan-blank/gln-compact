import AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPartStatements
import AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.Splitting.OpenComplement
import AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Assembly.PullbackReduction

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.B
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension Filter MvPowerSeries
open scoped MvPowerSeries.WithPiTopology
section
variable {A M O : Type} [CommRing A] [AddCommGroup M] [Module A M] [Group O] (ρ : O →* Module.End A M)
@[ext] structure SplitExtension (_ : O →* Module.End A M) where
  v : M
  x : O
instance : Mul (SplitExtension ρ) := ⟨fun a b => ⟨a.1 + ρ a.2 b.1, a.2 * b.2⟩⟩
instance : One (SplitExtension ρ) := ⟨⟨0, 1⟩⟩
instance : Inv (SplitExtension ρ) := ⟨fun a => ⟨-ρ a.2⁻¹ a.1, a.2⁻¹⟩⟩
theorem sd_m (a b : SplitExtension ρ) : a * b = ⟨a.1 + ρ a.2 b.1, a.2 * b.2⟩ := rfl
theorem sd_i (a : SplitExtension ρ) : a⁻¹ = ⟨-ρ a.2⁻¹ a.1, a.2⁻¹⟩ := rfl
theorem sd_o : (1 : SplitExtension ρ) = ⟨0, 1⟩ := rfl
instance : Group (SplitExtension ρ) := Group.ofLeftAxioms (fun a b c => by simp [sd_m, add_assoc, mul_assoc]) (fun a => by simp [sd_m, sd_o]) fun a => by simp [sd_m, sd_i, sd_o]
variable {g : ℕ} (x : Fin g ⊕ Fin g → O)
variable [TopologicalSpace O] {p : ℕ} [Fact p.Prime] (S : CuspidalExtension.ProPSurfaceGroup p g 0 O)
end
attribute [-simp] Fintype.sum_sum_type
variable {p : ℕ} [Fact p.Prime] {E : Type} [Group E] [TopologicalSpace E] {W : FrobeniusGroupData₂ p E} (L : ProfiniteLayer W)
end ProPGrothendieck.MarkedExtensions₂.B
