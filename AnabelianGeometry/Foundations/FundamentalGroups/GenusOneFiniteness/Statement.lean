import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOneTower.TraceFormulaWeight
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroFiniteness.Defs
import AnabelianGeometry.Foundations.Curves.FixedFieldModel.LevelData
import AnabelianGeometry.Foundations.FundamentalGroups.Specialization.GoodReductionData

noncomputable section
open Pointwise
namespace PadicSections
namespace G
open B MultiplicityOne₂

def Fin1.GenusFrobeniusHypotheses (l g₀ : ℕ) {n : ℕ} {K : Type} [Field K] (S : Set (ValuationSubring K)) {E : Type} [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] (π : E →* HE.GK K) (c : Fin n → π.ker) : Prop :=
  Continuous π ∧ Function.Surjective π ∧ HR.InertiaInnerOutside π S ∧
  ∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → HE.below u ∉ S → ∃ g, HE.FrobAt g u ∧
    ∃ (C : Cv l) (lab : Fin n → HPlace C.k C.L) (al : _) (ph : _) (e : E), π e = g ∧ IsGenus C.k C.L (g₀ : ℤ) ∧
      FrobeniusMarkingWitness π c C (Set.range lab) lab (GenusZeroNumberField.nrm u) al ph e

open Fin1

def GenusOneFiniteness : Prop :=
  ∀ (l n : ℕ), l.Prime → 1 ≤ n → ∀ (K : Type) [Field K] [NumberField K] (S : Set (ValuationSubring K)), S.Finite →
    Fin0.ContainsPlacesOverPrime l S → ∀ (E : ℕ → Type) [∀ i, Group (E i)] [∀ i, TopologicalSpace (E i)] [∀ i, IsTopologicalGroup (E i)]
    [∀ i, CompactSpace (E i)] [∀ i, T2Space (E i)] [∀ i, TotallyDisconnectedSpace (E i)]
    (π : ∀ i, E i →* HE.GK K) (c : ∀ i, Fin n → (π i).ker), (∀ i, GenusFrobeniusHypotheses l 1 S (π i) (c i)) →
  ∃ i j, i ≠ j ∧ ∃ ga, PreservesCuspGroups (π i) (π j) (c i) (c j) ga ∧
    ∃ Ps : E i ≃ₜ* E j, (∀ e, π j (Ps e) = π i e) ∧ ∀ x : (π i).ker, (Ps x : E j) = ga x

end G
end PadicSections
