import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.SectionDatum.LimitOfPlaces
import AnabelianGeometry.Foundations.FundamentalGroups.SectionDatum.UltrametricLemma
noncomputable section
open Classical Matrix Filter Finset
namespace PadicSections.G.PointAndCuspSections
open PadicSections.G.SectionDatumSenTheory PadicSections.G.HR
section W
variable {l : ℕ} [Fact l.Prime] (E : PruferCharEmbedding l) (k : FinitePadicSubfield l) {I : Type} [Fintype I]
abbrev N2 (l : ℕ) [Fact l.Prime] := PruferNode l 2 → ℂ_[l]
structure WallActionDatum (c : I → ℤ_[l]) where
  ψ : Au l → N2 l
  p : N2 l
  n : N2 l
  V : N2 l
  q : Au l → N2 l
  κ : Au l → PruferNode l 2 →+ PruferGroup l
  w : Fin 2 → N2 l
  u : I → Au l → N2 l
  ps : I → N2 l
  δ : I → I → Au l → N2 l
  pd : PeriodModuleDatum E ψ p ∧ Bd E 1 n ∧ ‖n 0‖ = 1 ∧ (∀ i, Bd E 1 (w i)) ∧ ‖w 0 0 - w 1 0‖ = 1 ∧ IsOrderOneVanishingOnSimplex E V ∧ ∃ K, ∀ σ, IsIsometryFixingField k σ → Bd E K (q σ)
  bd : ∀ σ, IsIsometryFixingField k σ → ∀ r j, Bd E 1 (u r σ) ∧ Bd E 1 (δ r j σ)
  eq : ∀ σ, IsIsometryFixingField k σ → ∀ x, chi σ * ψ σ x * ψ σ (-x) * σ (n x) * dq E σ (x 0 + x 1) = n x * dq E σ (x 0) * dq E σ (x 1) ∧
    (∀ r j, u j σ (-x) - u r σ (-x) = S E (x 0) * S E (x 1) * δ r j σ x) ∧
    (∀ i, x i = 0 → q σ x = 0 ∧ ∀ r, u r σ x = w i x - E.1 (κ σ x) / ψ σ x * σ (w i x)) ∧
    (1 < sm x → (∀ r, u r σ x = E.1 (κ σ x) / ψ σ x * σ (ps r x) - ps r x) ∧ chi σ * σ (V x) - V x =
      q σ x + ∑ r, ∑ j, zc (c r * c j) * (ps r x * n x * S E (x 0 + x 1) * δ r j σ x))
variable {E k} {c : I → ℤ_[l]} (D : WallActionDatum E k c)
end W
end PadicSections.G.PointAndCuspSections
