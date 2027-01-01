import ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.Defs
import ArtinConjecture.SolubleLayers.SelmerGroups.Representations.MatrixRepresentation
import ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.Main
import ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Main
import ArtinConjecture.SolubleLayers.ClassicalTheorems.Anticyclotomic
namespace ArtinSoluble.R.Setting
variable {p : ℕ} [Fact p.Prime] {g h x φ : 𝔾 p} {w : Place p} {S : Set (Place p)}

namespace Aux
omit [Fact p.Prime] in
theorem exists_comap {U : LimitField p} (h : IsFixedField U.toSubgroup) :
    ∃ M : Subgroup GQ, IsOpen (M : Set GQ) ∧ M.comap (toAbsoluteGalois p).toMonoidHom = U := by
  have e := Subgroup.comap_map_eq_self (f := (toAbsoluteGalois p).toMonoidHom) (H := U.toSubgroup) h
  refine ⟨_, ?_, e⟩
  rw [← ((toAbsoluteGalois p).continuous.isClosedMap.isQuotientMap (toAbsoluteGalois p).continuous toAbsGaloisRat_surjective).isOpen_preimage]
  have := U.isOpen
  change IsOpen (U.toSubgroup : Set (𝔾 p)) at this
  rwa [← e] at this

theorem toAbsGaloisRat_eq_one_or_mem_inertia (hw : w ∉ pPlaces p) (hg : g ∈ w.I) : toAbsoluteGalois p g = 1 ∨ ∃ v : QPlace, v.char ≠ p ∧ toAbsoluteGalois p g ∈ v.I := by
  by_cases hf : w.IsFixed
  · obtain ⟨v, hv, -, -, hI, -⟩ := hf.exists_qPlace
    exact .inr ⟨v, fun e => hw (hv.trans (by rw [e])), hI.mapsTo hg⟩
  · exact .inl (Place.IsMoving.toAbsoluteGalois_eq_one_of_mem_inertia hf hg)

theorem isComplexConjugation_conj₇ : GQ.IsComplexConjugation Qb.conj := by
  let _ := Qb.toC.toAlgebra
  have : IsScalarTower ℚ Qb ℂ := .of_algebraMap_eq' (Subsingleton.elim _ _)
  exact ⟨Qb.toC, Classical.epsilon_spec (p := fun c : GQ => ∀ x, Qb.toC (c x) = starRingEnd ℂ (Qb.toC x))
    ⟨(Complex.conjAe.restrictScalars ℚ).restrictNormal Qb, AlgEquiv.restrictNormal_commutes _ Qb⟩⟩

theorem isComplexConjugation_iff {c : GQ} : GQ.IsComplexConjugation c ↔ ∃ s : GQ, c = s * Qb.conj * s⁻¹ := by
  obtain ⟨j, hj⟩ := isComplexConjugation_conj₇
  constructor
  · rintro ⟨ι, h⟩
    obtain ⟨s, rfl⟩ := NumberField.ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ) j ι (Subsingleton.elim _ _)
    refine ⟨s, AlgEquiv.ext fun x => s.symm.injective (j.injective ((h x).trans ?_))⟩
    simp [hj]
  · rintro ⟨s, rfl⟩
    exact ⟨j.comp (s.symm : Qb →+* Qb), fun x => by simp [hj]⟩
end Aux

end ArtinSoluble.R.Setting
