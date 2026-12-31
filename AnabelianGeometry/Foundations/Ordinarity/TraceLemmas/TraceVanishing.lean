import AnabelianGeometry.Foundations.Ordinarity.TraceFormula.Statements

universe u

namespace PadicSections
namespace O
open PadicSections.B

noncomputable section

section TwistedTraceCyclicity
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


private theorem cyc {M : Type u} [AddCommGroup M] [Module k M] (p p' : Submodule k M) (hle : p ≤ p')
    [FiniteDimensional k p] [FiniteDimensional k p'] (f : M →ₗ[k] M) (U : M → M)
    (LA : p' →ₗ[k] p') (hLA : ∀ x, (LA x : M) = U x) (hA : ∀ x ∈ p', U x ∈ p)
    (hmul : ∀ x ∈ p, f x ∈ p') (hkey : ∀ x ∈ p', f (U x) ∈ p) :
    ∃ X : p →ₗ[k] p, (∀ x : p, (X x : M) = f (U x)) ∧ ∃ Y : p →ₗ[k] p,
      (∀ x : p, (Y x : M) = U (f x)) ∧ LinearMap.trace k p X = LinearMap.trace k p Y := by
  let A : p' →ₗ[k] p := LinearMap.codRestrict p (p'.subtype ∘ₗ LA) (fun x => by
    simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype]
    rw [hLA]; exact hA _ x.2)
  let B : p →ₗ[k] p' := LinearMap.codRestrict p' (f ∘ₗ p.subtype) (fun x => hmul _ x.2)
  have hAv : ∀ x, (A x : M) = U x := fun x => hLA x
  have hBv : ∀ x, (B x : M) = f x := fun x => rfl
  let X : p →ₗ[k] p := LinearMap.codRestrict p (f ∘ₗ p'.subtype ∘ₗ LA ∘ₗ Submodule.inclusion hle)
    (fun x => by
      simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype]
      rw [hLA]; exact hkey _ (hle x.2))
  have hXv : ∀ x : p, (X x : M) = f (U x) := fun x => by
    show f (LA (Submodule.inclusion hle x) : M) = _
    rw [hLA]; rfl
  refine ⟨X, hXv, A ∘ₗ B, fun x => by rw [LinearMap.comp_apply, hAv, hBv], ?_⟩
  rw [← LinearMap.trace_comp_comm' A B]
  exact (tr_sub p p' hle (B ∘ₗ A) X (fun x => by
      rw [LinearMap.comp_apply, hBv, hAv]; exact hkey _ x.2)
    (fun x => by rw [hXv, LinearMap.comp_apply, hBv, hAv])).symm

end TwistedTraceCyclicity

end

end O
end PadicSections
