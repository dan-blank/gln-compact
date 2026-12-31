import ArtinConjecture.GaloisFields.PadicHodgeTheory.Crystalline.ArtinianMatrices
import ArtinConjecture.SolubleLayers.Main.BoundaryPoints.Crystalline

set_option autoImplicit false
set_option maxHeartbeats 800000

open ArtinSoluble.P PadicHodge PadicHodge.W PadicHodge.G
open scoped Topology

namespace ArtinGaloisProofs.CrystallineTensorDual
noncomputable section

variable {p : ℕ} [Fact p.Prime] {H : Subgroup (Γ p)} {R : Type} [CommRing R] [Algebra (Qp p) R]

variable [Module.Finite (Qp p) R]

theorem crys_scale {U : Type} [AddCommGroup U] [Module (Qp p) U] [Module.Finite (Qp p) U] {μ : Γ p → (Qp p)ˣ}
    {T T' : Γ p → Module.End (Qp p) U} (h : IsCrys H (ofChar μ)) (hT : IsCrys H T)
    (e : ∀ g ∈ H, ∀ u, T' g u = (μ g : Qp p) • T g u) : IsCrys H T' := by
  refine crys_bilin h hT (LinearMap.lsmul (Qp p) U) ?_ fun g hg x u => ?_
  · exact eq_top_iff.2 fun v _ => Submodule.subset_span ⟨1, v, one_smul _ v⟩
  · simp only [LinearMap.lsmul_apply, ofChar_app, map_smul, e g hg, smul_smul, mul_comm]

end
end ArtinGaloisProofs.CrystallineTensorDual
