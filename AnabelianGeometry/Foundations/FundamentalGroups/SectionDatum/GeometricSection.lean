import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.SectionDatum.LimitOfPlaces
noncomputable section
open Classical
namespace PadicSections.G.SectionDatumSenTheory
open PadicSections.G.HR
section D
variable {l : ℕ} [Fact l.Prime] (ι : Qb →+* ℂ_[l]) (k : FinitePadicSubfield l) (s : Au l → TripodTowerAut l)
def Geo : Prop := ∃ s₀, Sec ι k s₀ ∧ IsPt ι k s₀ ∧ ∃ f : MarkedLineGaloisGroup l a3, ∀ σ, IsIsometryFixingField k σ → ∃ c ∈ Fpp l, ∀ z, f (s σ z) = c (s₀ σ (f z))
def H2 (U : Fam l 3) : Prop := ∀ x, ¬ Wall x → 1 < sm x → sm x < 2 → ∃ Θ, IsSen (fun σ => U σ x) Θ ∧ Θ * Θ + Θ = 0
end D
end PadicSections.G.SectionDatumSenTheory
