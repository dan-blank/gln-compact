import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Localization.FractionRing

namespace Science

theorem MinimalModels.exists_derivation_extend {R S T N : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T] [Algebra.FormallyEtale S T]
    [AddCommGroup N] [Module R N] [Module S N] [Module T N] [IsScalarTower R S N]
    [IsScalarTower S T N] [IsScalarTower R T N] (d : Derivation R S N) :
    ∃ d' : Derivation R T N, ∀ s, d' (algebraMap S T s) = d s := by
  have h := KaehlerDifferential.isBaseChange_of_formallyEtale R S T
  refine ⟨(h.lift d.liftKaehlerDifferential).compDer (KaehlerDifferential.D R T), fun s ↦ ?_⟩
  change h.lift d.liftKaehlerDifferential (KaehlerDifferential.D R T (algebraMap S T s)) = _
  rw [← KaehlerDifferential.map_D R R S T, ← d.liftKaehlerDifferential_comp_D s]
  exact h.lift_eq _ _

end Science
