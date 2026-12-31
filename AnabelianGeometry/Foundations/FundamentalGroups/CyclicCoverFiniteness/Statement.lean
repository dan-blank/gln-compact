import AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup
import AnabelianGeometry.Foundations.Statements.MarkedCurves.GenusZero
import AnabelianGeometry.Foundations.ProfiniteGroups.FrattiniSeries.Basic
import AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Basic
import AnabelianGeometry.Foundations.TraceFormula.CurveTraceFormula.Statement
import AnabelianGeometry.Foundations.FundamentalGroups.GenusOne.MarkedCurve
import AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOne.Defs
import AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOneTower.TraceFormulaWeight
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroFiniteness.Defs
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.Statement
import AnabelianGeometry.Foundations.FundamentalGroups.GenusOneFiniteness.Statement
import AnabelianGeometry.Foundations.FundamentalGroups.GenusOne.TorsionMarkings
import AnabelianGeometry.Foundations.Statements.ProLReconstruction.ProSigmaTower
import AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusUniqueness.LimitAlongPlaces

namespace PadicSections.G
open B HR MultiplicityOne₂ Fin1 FrattiniFrame

def FinH.IsCyclicCoverOfGenusZero {l n : ℕ} (C : Cv l) (lab : Fin n → HPlace C.k C.L) (io : C.L ≃ₐ[C.k] C.L) : Prop :=
  orderOf io = l ∧ IsGenus C.k (IntermediateField.fixedField (Subgroup.zpowers io)) 0 ∧ ∀ i x, io x ∈ (lab i).1 ↔ x ∈ (lab i).1
open FinH

namespace FinH
variable {K E₀ E : Type} [Field K] [Group E₀] [TopologicalSpace E₀] [IsTopologicalGroup E₀] [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] {n : ℕ}
def CyclicCoverHypotheses (l g₀ : ℕ) (S : Set (ValuationSubring K)) (π : E →* HE.GK K) : Prop :=
  Continuous π ∧ Function.Surjective π ∧ InertiaInnerOutside π S ∧ ∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → HE.below u ∉ S →
    ∃ g, HE.FrobAt g u ∧ ∃ (C : Cv l) (al : _) (ph : _) (e : E), π e = g ∧ IsGenus C.k C.L (g₀ : ℤ) ∧
      FrobeniusMarkingWitness π Fin.elim0 C ∅ Fin.elim0 (GenusZeroNumberField.nrm u) al ph e ∧ ∃ io, IsCyclicCoverOfGenusZero C (Fin.elim0 : Fin 0 → _) io
def IsOpenWithInertiaOffS (S : Set (ValuationSubring K)) (W : Subgroup (HE.GK K)) : Prop :=
  IsOpen (W : Set (HE.GK K)) ∧ ∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → HE.below u ∉ S → ∀ i, HE.InertAt i u → i ∈ W
def PuncturedAtFixedPointsOver (l g₀ : ℕ) (S : Set (ValuationSubring K)) (π₀ : E₀ →* HE.GK K) (W : Subgroup (HE.GK K)) (π : E →* HE.GK K)
    (c : Fin n → π.ker) (nu : π.ker →* MulAut π₀.ker) : Prop :=
  Continuous π ∧ π.range = W ∧ InertiaInnerOutside π S ∧ (∀ e : E, ∃ q, ∀ x, nu (MulAut.conjNormal e x) = q * nu x * q⁻¹) ∧
  ∀ u : ValuationSubring (HE.Cl K), u ≠ ⊤ → HE.below u ∉ S → ∀ g ∈ W, ∀ p D : ℕ, p.Prime → 1 ≤ D → HE.Fr p g u D →
    ∃ (C : Cv l) (lab : Fin n → HPlace C.k C.L) (al : _) (ph : _) (e : E) (al₀ : _) (ph₀ : _) (e₀ : E₀), π e = g ∧ π₀ e₀ = g ∧
      IsGenus C.k C.L (g₀ : ℤ) ∧ FrobeniusMarkingWitness π c C (Set.range lab) lab (p ^ D) al ph e ∧ (∃ io, IsCyclicCoverOfGenusZero C lab io) ∧
      FrobeniusMarkingWitness π₀ Fin.elim0 C ∅ Fin.elim0 (p ^ D) al₀ ph₀ e₀ ∧ (∀ s t, IsRes l s t → nu (al s) = MulAut.conj (al₀ t)) ∧
      ∀ a b : C.L, ph (algebraMap _ _ a) = algebraMap _ _ b → ph₀ (algebraMap _ _ a) = algebraMap _ _ b
def SxO (l g₀ : ℕ) (π : E →* HE.GK K) (c : Fin n → π.ker) (W' : Subgroup (HE.GK K)) (s : W' →* E) : Prop :=
  Continuous s ∧ (∀ g, π (s g) = g ∧ ActsInnerModFrattini l 3 π g) ∧ (∀ e, (∀ x ∈ π.ker, e * x = x * e) → ∃ g, s g = e) ∧
  ∀ (C : Cv l) lab Q al ph g, IsGenus C.k C.L (g₀ : ℤ) → FrobeniusMarkingWitness π c C (Set.range lab) lab Q al ph (s g) →
    ∃ y, y ∉ Set.range lab ∧ (∃ io, IsCyclicCoverOfGenusZero C (Fin.snoc lab y : Fin (n + 1) → _) io) ∧ ∃ V, CurveTraceFormula.lies V y ∧ CurveTraceFormula.keeps ph 1 V
end FinH

def CyclicCoverFiniteness : Prop :=
  ∀ (l g₀ : ℕ), l.Prime → 2 ≤ g₀ → ∀ (K : Type) [Field K] [NumberField K] (S : Set (ValuationSubring K)), S.Finite → Fin0.ContainsPlacesOverPrime l S →
  ∀ (E : ℕ → Type) [∀ i, Group (E i)] [∀ i, TopologicalSpace (E i)] [∀ i, IsTopologicalGroup (E i)]
    [∀ i, CompactSpace (E i)] [∀ i, T2Space (E i)] [∀ i, TotallyDisconnectedSpace (E i)] (π : ∀ i, E i →* HE.GK K), (∀ i, CyclicCoverHypotheses l g₀ S (π i)) → ∃ i j, i ≠ j ∧ ∃ Ps : E i ≃ₜ* E j, ∀ e, π j (Ps e) = π i e
def LevelPullback : Prop :=
  ∀ (l g₀ n : ℕ) [Fact l.Prime], 2 ≤ g₀ → ∀ (K : Type) [Field K] [NumberField K] (S : Set (ValuationSubring K)), S.Finite →
  ∀ (E₀ : Type) [Group E₀] [TopologicalSpace E₀] [IsTopologicalGroup E₀] [CompactSpace E₀] [T2Space E₀] [TotallyDisconnectedSpace E₀]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E]
    (π₀ : E₀ →* HE.GK K) W (π : E →* HE.GK K) (c : Fin n → π.ker) nu, IsOpenWithInertiaOffS S W → PuncturedAtFixedPointsOver l g₀ S π₀ W π c nu → LevelStepAt n → ∀ W' s, IsOpenWithInertiaOffS S W' → SxO l g₀ π c W' s →
  ∃ (E₁ : Type) (_ : Group E₁) (_ : TopologicalSpace E₁) (_ : IsTopologicalGroup E₁) (_ : CompactSpace E₁) (_ : T2Space E₁)
    (_ : TotallyDisconnectedSpace E₁) (π₁ : E₁ →* HE.GK K) (c₁ : Fin (n + 1) → π₁.ker) (nu₁ : _), PuncturedAtFixedPointsOver l g₀ S π₀ W' π₁ c₁ nu₁
end PadicSections.G
