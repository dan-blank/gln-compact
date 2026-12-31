import GaussianModel.MaassForms.TwoLegs.Covers.Defs
import GaussianModel.Foundations.Hecke.LaplaceTransforms
import GaussianModel.Foundations.Hecke.CompactDual
import GaussianModel.Foundations.Hecke.LFunctions.FunctionalEquation
import GaussianModel.Foundations.Ideles.Main
import GaussianModel.Foundations.Zeros.HarmonicAnalysis.Haar

noncomputable section
namespace Maass.Legs.Frobenius
open GaussianFoundations NumberField Filter GaussianFoundations.HeckeCharacters₂ GaussianFoundations.Statement
open GaussianFoundations.Ideles (Place pnorm primeClass Idele U pos)
open scoped Pointwise

variable {F : Type} [Field F] [NumberField F] {p q : ℕ}

variable (F) in
def units (p : ℕ) : Subgroup (Cl F) := .map (QuotientGroup.mk' _)
  { carrier := {x : Idele F | x ∈ Ideles.level F 1 ∧ ∀ v : Place F, (p : 𝓞 F) ∉ v.asIdeal → Ideles.fin v x = 1}
    one_mem' := ⟨one_mem _, by simp⟩
    mul_mem' := fun a b => ⟨mul_mem a.1 b.1, fun v m => by simp [a.2 v m, b.2 v m]⟩
    inv_mem' := fun a => ⟨inv_mem a.1, fun v m => by simp [a.2 v m]⟩ }

theorem mem_units {c : Cl F} : c ∈ units F p ↔ c ∈ unitsAt F p := .rfl

theorem units_le : units F p ≤ U F 1 := Subgroup.map_mono fun _ h => h.1

theorem isCompact_units : IsCompact (units F p : Set (Cl F)) := by
  refine (Ideles.isCompact_level.inter_right (t := {x | ∀ v : Place F, (p : 𝓞 F) ∉ v.asIdeal → Ideles.fin v x = 1}) ?_).image QuotientGroup.continuous_mk
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun v => isClosed_iInter fun _ => isClosed_eq (Ideles.continuous_fin v) continuous_const

end Maass.Legs.Frobenius
