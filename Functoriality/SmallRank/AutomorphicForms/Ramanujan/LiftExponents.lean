import Functoriality.SmallRank.AutomorphicForms.Ramanujan.Statement
import Functoriality.SmallRank.AutomorphicForms.TotallyRealFunctoriality.ArchimedeanExponents
section
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange
namespace LiftExponentCongruence
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open TotallyRealFunctoriality (IsTotallyRealOrCM₂ ofUnitaryCusp)
theorem cong_lift {F : Fld} [NumberField F] [IsTotallyReal F] (hi : TotallyRealFunctoriality.InfinitesimalCharInSquare) (Q : TotallyRealFunctoriality.QuadraticTowerSquare F) (π : CF F)
    (u : π.f.Unitary) {A' : Isob Q.k} (uA : AutomorphicTensorProduct.Unit A') (W : WBC Q.le {π} A') (d : ℝ) (φ : F →+* ℂ)
    (h : Cong d (exI φ π)) : ∃ φ' : Q.k →+* ℂ, ∀ σ ∈ A', Cong d (exI φ' σ) := by
  obtain ⟨φ', e⟩ := BaseChangeAndInduction.InductionLocalClassLemmas.ext_emb Q.le φ
  refine ⟨φ', fun σ hσ => ?_⟩
  have E := hi F Q {π} A' (TotallyRealFunctoriality.unit_one π.2 u) uA W φ'
  rw [e] at E
  have sub : ∀ a ∈ exI φ' σ, a ∈ exI φ π := fun a ha => by
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 ha
    have m : p ∈ isobaricInfinitesimalCharacter A' φ' := Multiset.mem_bind.2 ⟨σ, hσ, hp⟩
    rw [E] at m
    have m' : p ∈ π.f.inf φ := by simpa [isobaricInfinitesimalCharacter] using m
    exact Multiset.mem_map_of_mem _ m'
  exact fun a ha b hb => h a (sub a ha) b (sub b hb)
end LiftExponentCongruence
end CyclicBaseChange
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open TotallyRealFunctoriality (IsTotallyRealOrCM₂ ofUnitaryCusp)
open LiftExponentCongruence
theorem pFin (H : TotallyRealFunctoriality.TemperednessDescent.Hy) (tg : TGx) (c : Cls) (f : FiniteExponentInvariance) (i : InfiniteExponentInvariance) (t : T4S) (b : BdDn) : TemperedOfCongruentAtFinitePlace := by
  intro k _ tr π ⟨v, hv⟩
  obtain ⟨cc, hc, -⟩ := tg k tr
  exact t k tr π ((c k cc hc (exF v) (f k tr v) (ofUnitaryCusp π) π.2.2).1 hv)
theorem pInf (H : TotallyRealFunctoriality.TemperednessDescent.Hy) (tg : TGx) (c : Cls) (f : FiniteExponentInvariance) (i : InfiniteExponentInvariance) (t : T4S) (b : BdDn) : TemperedOfCongruentAtInfinity := by
  intro k _ tr π ⟨φ, hφ⟩
  rcases tr with h | h
  · have := h
    refine TotallyRealFunctoriality.TemperednessDescent.core H π (.inl h) ∅ fun Q A' _ Lf σ hσ => ?_
    obtain ⟨φ', hφ'⟩ := cong_lift H.hi Q (ofUnitaryCusp π) π.2.2 Lf.2.2.1 Lf.1 1 φ hφ
    obtain ⟨cc, hc, -⟩ := tg Q.k (.inr inferInstance)
    exact (c Q.k cc hc (exI φ') (i Q.k φ') σ (Lf.2.2.1 σ hσ)).1 (hφ' σ hσ)
  · have := h
    obtain ⟨cc, hc, -⟩ := tg k (.inr h)
    exact t k (.inr h) π ((c k cc hc (exI φ) (i k φ) (ofUnitaryCusp π) π.2.2).1 hφ)
theorem qAE (H : TotallyRealFunctoriality.TemperednessDescent.Hy) (tg : TGx) (c : Cls) (f : FiniteExponentInvariance) (i : InfiniteExponentInvariance) (t : T4S) (b : BdDn) : HalfCongruentBoundAE := by
  intro k _ tr π u h
  rcases h with ⟨v, hv⟩ | ⟨φ, hφ⟩
  · obtain ⟨cc, hc, -⟩ := tg k tr
    exact (c k cc hc (exF v) (f k tr v) π u).2 hv
  · rcases tr with h | h
    · have := h
      refine b k (.inl h) π (1 / 4) u fun Q A' W _ uA _ σ hσ => ?_
      obtain ⟨φ', hφ'⟩ := cong_lift H.hi Q π u uA W (1 / 2) φ hφ
      obtain ⟨cc, hc, -⟩ := tg Q.k (.inr inferInstance)
      exact (c Q.k cc hc (exI φ') (i Q.k φ') σ (uA σ hσ)).2 (hφ' σ hσ)
    · have := h
      obtain ⟨cc, hc, -⟩ := tg k (.inr h)
      exact (c k cc hc (exI φ) (i k φ) π u).2 hφ
end CyclicBaseChange
end
end
