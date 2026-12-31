import AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineQuotient.InertiaClosure

namespace AbsoluteGrothendieck.LocalLinesDensityOne.In
open AbsoluteGrothendieck.LocalLinesDensityOne AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia
noncomputable section
set_option synthInstance.maxHeartbeats 200000
variable {K : Type} [Field K] {Ω : Type} [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω]
  [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω]

theorem isAlgClosure_algebraicConstants : IsAlgClosure K (AA K Ω) := ⟨ge_closed K Ω, inferInstance⟩

def rsI : Kb K ≃ₐ[K] AA K Ω := by
  have := isAlgClosure_algebraicConstants (K := K) (Ω := Ω)
  exact IsAlgClosure.equiv K (Kb K) (AA K Ω)

def rsι : Kb K →+* Ω := (algebraMap (AA K Ω) Ω).comp (rsI (K := K) (Ω := Ω)).toAlgHom.toRingHom

theorem constantsEmbedding_apply (z : Kb K) : rsι (K := K) (Ω := Ω) z = algebraMap (AA K Ω) Ω (rsI z) := rfl

theorem constantsEmbedding_algebraMap (c : K) : rsι (K := K) (Ω := Ω) (algebraMap K (Kb K) c) = algebraMap K Ω c := by
  rw [constantsEmbedding_apply, AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply]

theorem exists_constantsEmbedding_eq {z : Ω} (hz : IsAlgebraic K z) : ∃ w : Kb K, rsι (K := K) (Ω := Ω) w = z :=
  ⟨rsI.symm ⟨z, mem_algebraicClosure_iff.2 hz⟩, by rw [constantsEmbedding_apply, AlgEquiv.apply_symm_apply]; rfl⟩

end
end AbsoluteGrothendieck.LocalLinesDensityOne.In
