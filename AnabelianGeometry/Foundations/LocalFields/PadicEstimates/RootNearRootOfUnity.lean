import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.SectionDatum.PeriodModule
noncomputable section
open Classical IntermediateField
namespace PadicSections.G.RootNearRootOfUnity
open PadicSections.G.SectionDatumSenTheory PadicSections.G.HR
set_option linter.unusedSectionVars false

variable {l n : ℕ} [hl : Fact l.Prime] {F : Type} [Field F] {a : Fin n → Option F}

theorem norm_two (hl2 : l ≠ 2) : ‖(2 : ℂ_[l])‖ = 1 := by
  have h0 : ∀ N : ℕ, (((N : ℚ_[l]) : PadicAlgCl l) : ℂ_[l]) = (N : ℂ_[l]) := fun N => by norm_cast
  rw [show (2 : ℂ_[l]) = ((2 : ℕ) : ℂ_[l]) by norm_num, ← h0 2, PadicComplex.norm_extends,
    PadicAlgCl.norm_extends, Padic.norm_natCast_eq_one_iff]
  exact (Nat.coprime_primes hl.out Nat.prime_two).2 hl2

end PadicSections.G.RootNearRootOfUnity
