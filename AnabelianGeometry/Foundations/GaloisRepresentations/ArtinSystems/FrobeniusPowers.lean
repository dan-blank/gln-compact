import Mathlib
import AnabelianGeometry.Foundations.GaloisRepresentations.ArtinSystems.GeometricSubgroup
import AnabelianGeometry.Foundations.GaloisRepresentations.ArtinSystems.LevelLimitUniqueness

namespace PadicSections.G.GeometricGaloisSubgroup

open PadicSections.G.RepresentationTraceConjugacy PadicSections.G.ProfiniteSystemConjugacy HE

theorem kSet_symm {L : Type} [Field L] (p : ℕ) (g : GK L) {x : Cl L}
    (hx : x ∈ kSet (K := L) p) : g.symm x ∈ kSet (K := L) p := by
  obtain ⟨n, hn, h⟩ := hx
  exact ⟨n, hn, by rw [← map_pow, h]⟩

instance geometricGaloisSubgroup_normal (L : Type) [Field L] (p : ℕ) : (GeometricGaloisSubgroup₅ L p).Normal := by
  refine ⟨fun n hn g x hx => ?_⟩
  show g (n (g.symm x)) = x
  rw [hn _ (kSet_symm p g hx)]
  exact g.apply_symm_apply x

def PositiveFrobeniusOnConstants (L : Type) [Field L] (p : ℕ) : Set (GK L) :=
  {e | ∃ a : ℕ, 1 ≤ a ∧ ∀ x ∈ kSet (K := L) p, e x = x ^ (p ^ a)}

end PadicSections.G.GeometricGaloisSubgroup

namespace PadicSections.G

open PadicSections.G.RepresentationTraceConjugacy PadicSections.G.ProfiniteSystemConjugacy PadicSections.G.GoodGraphLimit PadicSections.G.GeometricGaloisSubgroup HE

def GeometricSubgroupProfinite : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (kb L : Type) [Field kb] [Finite kb] [CharP kb p] [Field L]
    [Algebra kb L], B.IsFunField kb L →
    IsClosed ((GeometricGaloisSubgroup₅ L p : Subgroup (GK L)) : Set (GK L)) ∧ commutator (GK L) ≤ GeometricGaloisSubgroup₅ L p ∧
      CompactSpace (GK L) ∧ TotallyDisconnectedSpace (GK L)

def GaloisDensityAndGeneration : Prop :=
  ∀ (p : ℕ), p.Prime →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K →
    Dense (PositiveFrobeniusOnConstants K p) ∧ ∃ g0 : GK K,
      (Subgroup.closure (insert g0 ((GeometricGaloisSubgroup₅ K p : Subgroup (GK K)) : Set (GK K)))).topologicalClosure = ⊤

end PadicSections.G
