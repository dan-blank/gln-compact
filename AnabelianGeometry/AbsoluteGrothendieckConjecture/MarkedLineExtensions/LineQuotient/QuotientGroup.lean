import AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineQuotient.AlgebraicConstants
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.KummerTheory.OpenSubgroupCharacters
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.KummerTheory.MaximalProPExtension

namespace AbsoluteGrothendieck.LocalLinesDensityOne.In
open AbsoluteGrothendieck.LocalLinesDensityOne AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia
noncomputable section
set_option synthInstance.maxHeartbeats 200000
variable {K : Type} [Field K] {Ω : Type} [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω]
  [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω] {n : ℕ} (y : Fin n → K)

abbrev PuncturedLineQuotientGroup : Type := (Ω ≃ₐ[RatFunc K] Ω) ⧸ N0 (Ω := Ω) y

def gp : PuncturedLineQuotientGroup (Ω := Ω) y →* AbsGaloisGroup₂ K :=
  QuotientGroup.lift (N0 y) rs fun γ h => MonoidHom.mem_ker.2 ((constantsRestriction_eq_one_iff γ).2 (cl_geo y h))

theorem mk_eq_one_of_mem_outsideInertia {γ : Ω ≃ₐ[RatFunc K] Ω} (h : γ ∈ InertiaElementsOutside y) : (γ : PuncturedLineQuotientGroup (Ω := Ω) y) = 1 :=
  (QuotientGroup.eq_one_iff γ).2 (outsideInertia_subset_closure h)

variable {y} {M : ℕ+} {ζ R : Ω}

end
end AbsoluteGrothendieck.LocalLinesDensityOne.In
