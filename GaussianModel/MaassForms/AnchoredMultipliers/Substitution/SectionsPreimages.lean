import GaussianModel.MaassForms.Curve.Sections
import GaussianModel.MaassForms.RichFields.Cancellation

namespace Maass.Anchored
open GaussianFoundations GaussianFoundations.Galois Lin.Sub

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {ι κ : Type} [Finite ι] [Finite κ]
  {C : Curve Ω G P} {v : C.Var} {T : Frame Ω G P} {f : Ω.Map ι κ} {X : Ω.Sub κ}

theorem pow_le_preimage {Q : Ω.Sub Unit} (i : Indep f.graph Q) : Q.pow ι ≤ f.preimage (Q.pow κ) := fun x m => by
  obtain ⟨y, r⟩ := mem_map_fst.1 ((map_inf_pow i .fst).ge (show x ∈ _ by simpa using m))
  rw [pow_sum, rel_inf, rel_prod, Lin.Map.rel_graph] at r
  exact Lin.Map.mem_preimage.2 (r.1 ▸ r.2.2)

end Maass.Anchored
