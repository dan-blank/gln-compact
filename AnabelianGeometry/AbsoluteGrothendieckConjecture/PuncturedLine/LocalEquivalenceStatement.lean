import AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.Statement

namespace AbsoluteGrothendieck.PuncturedLineGroup
open NumberField IsDedekindDomain AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open AbsoluteGrothendieck.ConfigurationProductFibres (Big)
open AbsoluteGrothendieck.DegreeOnePrimeRigidity (Hat Val IsDegreeOrHalfDegree)
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂ Eps Pre0 IsCyclotomicMarking Dcl Imm)
open AbsoluteGrothendieck.GenusZeroProLGluing (IsEmbeddingOverBase)
noncomputable section

def CurveQuotientField (p : ℕ) [Fact p.Prime] : Prop := ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (x : Fin n → π.ker) (full : Prop), Continuous π → ProfiniteSurfaceGroupLocal.IsQuotE p π.ker.subtype π x g full →
    ∃ (KK : Type) (_ : Field KK) (_ : Algebra (Qb p) KK) (ac : E →* RingAut KK), ProfiniteSurfaceGroupLocal.IsSemilinearTowerAction₂ p π ⊥ x g ac
def LocalTheoremEquivalence (p : ℕ) [Fact p.Prime] : Prop := p ≠ 2 → ∀ (Γ : Subgroup (padicAbsGaloisGroup p)) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* Γ) (g n : ℕ)
    (α β : Fin g → π.ker) (x : Fin n → π.ker),
    IsOpen (Γ : Set (padicAbsGaloisGroup p)) → Continuous π → Function.Surjective π → 1 ≤ n → 3 ≤ 2 * g + n →
    ProfiniteSurfaceGroupLocal.PreAll α β x → ProfiniteSurfaceGroupLocal.MkAll p π x →
    ((∀ N : Subgroup π.ker, IsOpen (N : Set π.ker) → ∃ U ≤ N, ProfiniteSurfaceGroupLocal.IsOpenNormalInExtension p π U ∧ ProfiniteSurfaceGroupLocal.HypW p π x U) ↔
      ProfiniteSurfaceGroupLocal.IsQuotE p π.ker.subtype π x g True)
end
end AbsoluteGrothendieck.PuncturedLineGroup
