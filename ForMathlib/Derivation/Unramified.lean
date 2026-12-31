import ForMathlib.Derivation.Basic
later_mathlib

noncomputable section

namespace Algebra

section Lift

variable {R S T M : Type*} [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra S T]
  [Algebra R T] [IsScalarTower R S T] [AddCommGroup M] [Module R M] [Module T M]
  [IsScalarTower R T M]

theorem FormallyEtale.of_bijective_mapBaseChange [FormallySmooth R T]
    (h : Function.Bijective (KaehlerDifferential.mapBaseChange R S T)) : FormallyEtale S T := by
  constructor <;> refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  · obtain ⟨ω, rfl⟩ := KaehlerDifferential.map_surjective R S T x
    exact (KaehlerDifferential.exact_mapBaseChange_map R S T ω).2 (h.2 ω)
  · have δ_eq_zero : H1Cotangent.δ R S T x = 0 :=
      h.1 (by rw [(H1Cotangent.exact_δ_mapBaseChange R S T).apply_apply_eq_zero, map_zero])
    obtain ⟨z, rfl⟩ := (H1Cotangent.exact_map_δ R S T x).1 δ_eq_zero
    rw [Subsingleton.elim z 0, map_zero]

end Lift

end Algebra
