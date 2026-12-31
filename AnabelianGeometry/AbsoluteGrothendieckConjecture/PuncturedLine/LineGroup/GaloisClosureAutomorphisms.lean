import AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.InertiaKummerStatement

namespace AbsoluteGrothendieck.PuncturedLineInertia.LineGaloisGroup
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0 Topology
noncomputable section

theorem algEquiv_stabilizer_mem_nhds_one {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra.IsIntegral K L] (x : L) :
    {g : L ≃ₐ[K] L | g x = x} ∈ 𝓝 (1 : L ≃ₐ[K] L) :=
  (stabilizer_isOpen_of_isIntegral (K := K) x).mem_nhds (Subgroup.one_mem _)

variable {p : ℕ} [Fact p.Prime]

def ratFuncCoefficientwiseAction (σ : padicAbsGaloisGroup p) : RatFunc (Qb p) ≃+* RatFunc (Qb p) :=
  IsFractionRing.ringEquivOfRingEquiv (Polynomial.mapEquiv σ.toRingEquiv)

theorem ratFuncGaloisAction_algebraMap_polynomial (σ : padicAbsGaloisGroup p) (f : Polynomial (Qb p)) :
    ratFuncCoefficientwiseAction σ (algebraMap _ _ f) = algebraMap _ (RatFunc (Qb p)) (f.map σ.toRingEquiv.toRingHom) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap _ f

theorem ratFuncGaloisAction_X (σ : padicAbsGaloisGroup p) : ratFuncCoefficientwiseAction σ RatFunc.X = RatFunc.X := by
  rw [← RatFunc.algebraMap_X, ratFuncGaloisAction_algebraMap_polynomial, Polynomial.map_X]

theorem ratFuncGaloisAction_C (σ : padicAbsGaloisGroup p) (c : Qb p) : ratFuncCoefficientwiseAction σ (RatFunc.C c) = RatFunc.C (σ c) := by
  rw [← RatFunc.algebraMap_C, ratFuncGaloisAction_algebraMap_polynomial, Polynomial.map_C, RatFunc.algebraMap_C]; rfl

theorem ratFunc_ringHom_ext {M : Type} [Field M] (f g : RatFunc (Qb p) →+* M) (h1 : f RatFunc.X = g RatFunc.X)
    (h2 : ∀ c, f (RatFunc.C c) = g (RatFunc.C c)) : f = g := by
  refine IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial (Qb p))) (Polynomial.ringHom_ext (fun c => ?_) ?_)
  · simpa using h2 c
  · simpa using h1

end
end AbsoluteGrothendieck.PuncturedLineInertia.LineGaloisGroup
