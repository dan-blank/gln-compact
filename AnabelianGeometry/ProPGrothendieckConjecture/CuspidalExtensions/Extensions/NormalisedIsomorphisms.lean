import AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Extensions.ClosedSubgroupOfPairs
import AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Extensions.LiftConstruction
import AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Extensions.FiltrationQuotient

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative NumberField ProPGrothendieck.MeasureValuedCocycles
section
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {B F E B' B'' P E' P' E'' : Type} [Group B] [TopologicalSpace B] [Group F] [TopologicalSpace F]
  [Group E] [TopologicalSpace E] [Group B'] [TopologicalSpace B'] [Group B''] [TopologicalSpace B''] [Group P] [TopologicalSpace P] [Group E'] [TopologicalSpace E']
  [Group P'] [TopologicalSpace P'] [Group E''] [TopologicalSpace E''] {χ : B →* ℤ_[p]ˣ}
  {M : Mx χ g n F E} {r : B' →* E} {r' : B'' →* E} (A : AddedCusp M r P E') (A' : AddedCusp M r' P' E'')
def isNormalisedIsoOverBases (α : P ≃* P') : Prop := Continuous α ∧ Continuous α.symm ∧ (∀ q, A'.φ (α q) = A.φ q) ∧
  (∀ k t, IsConj (A'.N.S.c k (ofAdd t)) (α (A.N.S.c k (ofAdd t)))) ∧
  ∀ t, α (A.N.S.c (Fin.last n) (ofAdd t)) = A'.N.S.c (Fin.last n) (ofAdd t)
theorem exists_isNormalisedIsoOverBases [Pf P] [Pf P'] (α : P ≃ₜ* P') (h : IsAddedCuspEquivariantIso A A' (fun _ => 1) ⊥ α) : ∃ β : P ≃* P', isNormalisedIsoOverBases A A' β := by
  obtain ⟨h1, h2, ⟨k, h3, h4⟩, -⟩ := h
  have hc : Continuous (α.toMulEquiv.trans (MulAut.conj k⁻¹)) := by
    change Continuous fun x => k⁻¹ * α x * k⁻¹⁻¹
    fun_prop
  refine ⟨α.toMulEquiv.trans (MulAut.conj k⁻¹), hc, ?_, fun q => ?_, fun i t => ?_, fun t => ?_⟩
  · change Continuous fun x => α.symm (k⁻¹⁻¹ * x * k⁻¹)
    fun_prop
  · change A'.φ (k⁻¹ * α q * k⁻¹⁻¹) = _
    simp [h3, h1]
  · refine isConj_map_ofAdd_of_isConj_one (α.toMulEquiv.trans (MulAut.conj k⁻¹)).toMonoidHom hc _ _ ?_ t
    exact (h2 i).trans (isConj_iff.2 ⟨k⁻¹, rfl⟩)
  · have := map_ofAdd_eq_ofAdd_mul_of_map_one (α.toMulEquiv.trans (MulAut.conj k⁻¹)).toMonoidHom hc (A.N.S.c (Fin.last n)) (A'.N.S.c (Fin.last n)) 1 (by
      change k⁻¹ * α _ * k⁻¹⁻¹ = _
      rw [h4]; group) t
    rwa [one_mul] at this
end
end ProPGrothendieck.CuspidalExtension
