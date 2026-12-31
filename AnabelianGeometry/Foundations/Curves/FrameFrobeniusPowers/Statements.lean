import Mathlib
import AnabelianGeometry.Foundations.Curves.FrameFrobeniusPowers.PowerSubfield

noncomputable section

open Classical

namespace PadicSections.G.FrobeniusPowerStatements

open PadicSections.G.Mv PadicSections.G.ThetaVarieties PadicSections.G.TwistFrame₂ PadicSections.G.FrobeniusPowerFrame

def TwQ : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] (K : Type) [Field K] [CharP K p] (k : Type) [Field k]
    [Algebra K k] [IsAlgClosure K k], l ≠ p → (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) → ∀ 𝒯 : T2 K k, 𝒯.IsValidTowerPair l →
  ∀ (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra k Ω] [IsScalarTower K k Ω], IsUniversalDomain p K k Ω → IsUniversalDomain p k k Ω →
  ∀ [CharP k p] [PerfectRing k p] (N : Subgroup 𝒯.Pg), 𝒯.IsTowerPairLevel N → ∀ 𝓕 : Fr 𝒯 Ω l N, 𝓕.IsValidLevelFrame p → ∀ i : ℕ,
  ∀ Zm' : CurveModelData k Ω (FrobeniusPowerField 𝒯 p i 𝓕.Z), Zm'.ok → ∀ J : Zm'.C.F →ₐ[Ω] 𝓕.Zm.C.F,
    (J : Zm'.C.F →+* 𝓕.Zm.C.F).comp Zm'.j =
      𝓕.Zm.j.comp (IntermediateField.inclusion (frobeniusPowerField_le 𝒯 p i 𝓕.Z) : FrobeniusPowerField 𝒯 p i 𝓕.Z →+* 𝓕.Z) →
    IsFrobeniusTwistMap k p i Zm'.C 𝓕.Zm.C J

end PadicSections.G.FrobeniusPowerStatements
