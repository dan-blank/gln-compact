import AnabelianGeometry.Foundations.Ordinarity.TraceFormula.Statements

universe u

namespace PadicSections
namespace O
open PadicSections.B

noncomputable section

section OTTPfTStab2H
variable {k F : Type u} [Field k] [Field F] [Algebra k F]

private theorem tr_sub {M : Type u} [AddCommGroup M] [Module k M] (p p' : Submodule k M)
    (hle : p ≤ p') [FiniteDimensional k p'] (L1 : p' →ₗ[k] p') (L0 : p →ₗ[k] p)
    (hin : ∀ x : p', (L1 x : M) ∈ p) (h : ∀ x : p, (L0 x : M) = L1 ⟨x, hle x.2⟩) :
    LinearMap.trace k p' L1 = LinearMap.trace k p L0 := by
  have hf : ∀ x, L1 x ∈ p.comap p'.subtype := fun x => hin x
  rw [← LinearMap.trace_restrict_eq_of_forall_mem _ L1 hf,
    ← LinearMap.trace_conj' _ (Submodule.comapSubtypeEquivOfLe hle)]
  congr 1
  ext x
  rw [LinearEquiv.conj_apply]
  simp [h]

end OTTPfTStab2H

end

end O
end PadicSections
