import Mathlib
import ForMathlib.Compatibility.MemLp
import AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.NumberFieldInstance
import AnabelianGeometry.Foundations.FundamentalGroups.GroupOfPairs.KernelBijection

noncomputable section

namespace PadicSections
namespace G

open GenusZeroSpecialisation HR

namespace InnerInertia

theorem fix {k' : Type} [Field k'] (l : ℕ) {n : ℕ} (a : Fin n → Option k') (ρ : MarkedLineTower l a ≃+* MarkedLineTower l a)
    (h1 : FixesLineCoordinate l a ρ) (h2 : ∀ c : k', ρ (cM l a c) = cM l a c) (r : RatFunc k') :
    ρ (algebraMap (RatFunc k') (MarkedLineTower l a) r) = algebraMap (RatFunc k') (MarkedLineTower l a) r := by
  have key : ρ.toRingHom.comp (algebraMap (RatFunc k') (MarkedLineTower l a)) =
      algebraMap (RatFunc k') (MarkedLineTower l a) := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial k'))
    apply Polynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, RatFunc.algebraMap_C, RingEquiv.toRingHom_eq_coe,
        RingEquiv.coe_toRingHom]
      rw [← RatFunc.algebraMap_eq_C]
      exact h2 c
    · simp only [RingHom.comp_apply, RatFunc.algebraMap_X, RingEquiv.toRingHom_eq_coe,
        RingEquiv.coe_toRingHom]
      exact h1
  exact DFunLike.congr_fun key r

theorem act_eq {K : Type} [Field K] (g : HE.GK K) (u : ValuationSubring (HE.Cl K))
    (h : ∀ x, g x ∈ u ↔ x ∈ u) : HE.act g u = u := by
  ext x
  show g.symm x ∈ u ↔ x ∈ u
  have := h (g.symm x)
  rw [AlgEquiv.apply_symm_apply] at this
  exact this.symm

end InnerInertia

end G
end PadicSections
