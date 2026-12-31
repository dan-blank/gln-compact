import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.SectionDatum.LimitOfPlaces
noncomputable section
open Classical Matrix Filter
namespace PadicSections.G.SenCyclotomicExtensions
open PadicSections.G.SectionDatumSenTheory PadicSections.G.HR
section C
variable {l : ℕ} [Fact l.Prime] (k : FinitePadicSubfield l) {w : ℕ}
abbrev PadicIntVector (l w : ℕ) [Fact l.Prime] := Fin w → ℤ_[l]
abbrev PadicIntMatrix (l w : ℕ) [Fact l.Prime] := Matrix (Fin w) (Fin w) ℤ_[l]
end C
section F
variable {l : ℕ} [Fact l.Prime] (ι : SectionDatumSenTheory.Qb →+* ℂ_[l]) {L : Type} [Field L] [Algebra SectionDatumSenTheory.Qb L]
def IsFermatFunctionField (n : ℕ) (u v : L) : Prop := B.IsFunField SectionDatumSenTheory.Qb L ∧ u ^ n + v ^ n = 1 ∧ Transcendental SectionDatumSenTheory.Qb u ∧ IntermediateField.adjoin SectionDatumSenTheory.Qb {u, v} = ⊤
variable (n : ℕ) (u v : L)
end F
structure FermatCurveSectionDatum (l : ℕ) [Fact l.Prime] (L : Type) [Field L] [Algebra SectionDatumSenTheory.Qb L] where
  E : PruferCharEmbedding l
  ι : SectionDatumSenTheory.Qb →+* ℂ_[l]
  ρ : PruferNode l 2 → MarkedLineTower l a3
  N : ℕ
  k : FinitePadicSubfield l
  s : Au l → TripodTowerAut l
  j : L →+* MarkedLineTower l a3
  sL : Au l → B.ConstantPreservingAut₃ SectionDatumSenTheory.Qb L
  u : L
  v : L
  w : ℕ
  m : MarkedLineGaloisGroup l a3 → PadicIntVector l w
  A : Au l → PadicIntMatrix l w
  sec : l ≠ 2 ∧ 1 ≤ N ∧ Rts (q3 l) ρ ∧ Sec ι k s ∧ IsTowerLayer₄ k s (LevelFixingSubgroup ρ N) j sL ∧ IsFermatFunctionField (l ^ N) u v ∧ j u ^ l ^ N = tM l a3
  tb : IsUnramifiedCharacter₄ (LevelFixingSubgroup ρ N) m ∧ (∀ t, ∃ g ∈ LevelFixingSubgroup ρ N, m g = t) ∧
    (∀ r (n : MarkedLineGaloisGroup l a3 → ZMod (l ^ r)), IsUnramifiedCharacter₄ (LevelFixingSubgroup ρ N) n → ∃ a, ∀ g ∈ LevelFixingSubgroup ρ N, n g = PadicInt.toZModPow r (a ⬝ᵥ m g)) ∧
    ∀ n : MarkedLineGaloisGroup l a3 → ℂ_[l], IsUnramifiedCharacter₄ (LevelFixingSubgroup ρ N) n → ∃ a : Fin w → ℂ_[l], ∀ g ∈ LevelFixingSubgroup ρ N, n g = ∑ i, a i * zc (m g i)
  act : (∀ σ, IsIsometryFixingField k σ → (∀ τ, IsIsometryFixingField k τ → A (σ * τ) = A σ * A τ) ∧ ∀ f ∈ LevelFixingSubgroup ρ N, ∀ f', twIsConj (s σ) f f' → m f' = A σ *ᵥ m f) ∧
    ∀ ε > (0 : ℝ), HoldsOnOpenSubgroup₂ fun σ => ∀ i i', ‖(A σ - 1) i i'‖ ≤ ε
section X
variable {l : ℕ} [Fact l.Prime] {L : Type} [Field L] [Algebra SectionDatumSenTheory.Qb L] (X : FermatCurveSectionDatum l L)
def pv {ι : SectionDatumSenTheory.Qb →+* ℂ_[l]} (P : Pc ι) (y : MarkedLineTower l a3) : ℂ_[l] := if h : y ∈ P.W then P.f ⟨y, h⟩ else 0
end X
end PadicSections.G.SenCyclotomicExtensions
