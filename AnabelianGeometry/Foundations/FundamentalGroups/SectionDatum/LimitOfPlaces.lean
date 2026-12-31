import Mathlib
import AnabelianGeometry.Foundations.FundamentalGroups.SectionDatum.PeriodModule
import AnabelianGeometry.Foundations.FundamentalGroups.SectionDatum.OrbitSums
noncomputable section
open Classical Matrix Filter
namespace PadicSections.G.SectionDatumSenTheory
open PadicSections.G.HR
section D
variable {l : ℕ} [Fact l.Prime] (E : PruferCharEmbedding l) (ι : Qb →+* ℂ_[l]) (e : PruferGroup l → Qb) (k : FinitePadicSubfield l)
def LevelFixingSubgroup (ρ : PruferNode l 2 → MarkedLineTower l a3) (N : ℕ) : Set (MarkedLineGaloisGroup l a3) := {g | ∀ x, l ^ N • x = 0 → g (ρ x) = ρ x}
def IsUnramifiedCharacter₄ {A : Type} [AddCommGroup A] [TopologicalSpace A] (H : Set (MarkedLineGaloisGroup l a3)) (n : MarkedLineGaloisGroup l a3 → A) : Prop :=
  (∀ g ∈ H, ∀ h ∈ H, n (g * h) = n g + n h) ∧ ContinuousOn n H ∧ ∀ W : PuncturedLineTowerPlace l a3, ∀ g ∈ H, g ∈ twStab W → n g = 0
def IsTowerLayer₄ (s : Au l → TripodTowerAut l) (H : Set (MarkedLineGaloisGroup l a3)) {L : Type} [Field L] [Algebra Qb L] (j : L →+* MarkedLineTower l a3)
    (sL : Au l → B.ConstantPreservingAut₃ Qb L) : Prop := (∀ c, j (algebraMap Qb L c) = cM l a3 c) ∧ (∀ z, z ∈ j.range ↔ ∀ g ∈ H, g z = z) ∧
  ∀ σ, IsIsometryFixingField k σ → ∀ z, j ((sL σ).σ z) = s σ (j z)
end D
end PadicSections.G.SectionDatumSenTheory
