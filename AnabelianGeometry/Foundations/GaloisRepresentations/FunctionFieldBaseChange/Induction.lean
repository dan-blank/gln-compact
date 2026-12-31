import AnabelianGeometry.Foundations.GaloisRepresentations.FunctionFieldBaseChange.CommonElement
import AnabelianGeometry.Foundations.RepresentationTheory.Induction.InducedMatrices
import AnabelianGeometry.Foundations.GaloisRepresentations.FiniteExtension.PolynomialLemmas
noncomputable section
open Classical Polynomial Matrix
namespace PadicSections.G.PurityGeneralLinear.Induction₄
open HE FunctionFieldLanglands CommonElement InducedMatrices ProductFormulaTraceTheory.InductionInGroup
theorem ind {R G : Type} [CommRing R] [Group G] {H : Subgroup G} {d : ℕ} {f : ProductFormulaTraceTheory.MatrixValuedFunction G R d} [H.FiniteIndex] (hf : ProductFormulaTraceTheory.IsMultiplicativeOn₄ H f) :
    ∃ U : G →* GL (Fin (H.index * d)) R, (∀ g, (∀ x, x⁻¹ * g * x ∈ H ∧ f (x⁻¹ * g * x) = 1) → U g = 1) ∧
    (∀ g (ι : Type) [Fintype ι] (y : ι → G) (m : ι → ℕ), IsCosetOrbitRepresentatives H g y m → (∀ i, m i ≠ 0) → (U g).val.charpolyRev = ∏ i, expand R (m i) (f ((y i)⁻¹ * g ^ m i * y i)).charpolyRev) ∧
    ∀ i j, ∃ x y a b, ∀ g, (U g).val i j = ex H f (x * g * y) a b := by
  have := Fintype.ofFinite (G ⧸ H)
  obtain ⟨q, h⟩ : ∃ q : G ⧸ H → G, IsLeftTransversal H q := ⟨Quotient.out, fun x => by
    simp only [← QuotientGroup.eq, QuotientGroup.out_eq']; exact existsUnique_eq⟩
  have h1 : ∀ x : G, x⁻¹ * 1 * x ∈ H ∧ f (x⁻¹ * 1 * x) = 1 := by simp [hf.1]
  let e : (G ⧸ H) × Fin d ≃ Fin (H.index * d) := Fintype.equivFinOfCardEq (by simp [Subgroup.index])
  let U : G →* Matrix ((G ⧸ H) × Fin d) ((G ⧸ H) × Fin d) R := ⟨⟨bm H f q q, inducedBlockMatrix_eq_one h 1 h1⟩, fun a b => (inducedBlockMatrix_mul₃ hf _ h _ a b).symm⟩
  have hU : ∀ g (ι : Type) [Fintype ι] (r : ι → G), IsLeftTransversal H r → U g = bm H f q r g * bm H f r q 1 ∧
      bm H f r r g = bm H f r q 1 * bm H f q r g := fun g ι _ r hr => by
    rw [inducedBlockMatrix_mul₃ hf _ h, inducedBlockMatrix_mul₃ hf _ hr, mul_one, one_mul]; exact ⟨rfl, rfl⟩
  refine ⟨((reindexAlgEquiv R R e).toRingEquiv.toMonoidHom.comp U).toHomUnits, fun g hg => Units.ext ?_, fun g ι _ y m hr hm => ?_,
    fun i j => ⟨(q (e.symm i).1)⁻¹, q (e.symm j).1, (e.symm i).2, (e.symm j).2, fun g => rfl⟩⟩
  · change reindexAlgEquiv R R e (bm H f _ _ g) = 1
    rw [inducedBlockMatrix_eq_one h g hg, map_one]
  · obtain ⟨m, rfl⟩ : ∃ m' : ι → ℕ, m = fun i => m' i + 1 := ⟨fun i => m i - 1, funext fun i => by have := hm i; dsimp only; omega⟩
    change (reindex e e (U g)).charpolyRev = _
    rw [← reverse_charpoly, charpoly_reindex, reverse_charpoly, ← charpolyRev_induced_eq_prod_expand hf hr, (hU g _ _ (tv_pow_mul_of_rp hr)).1, (hU g _ _ (tv_pow_mul_of_rp hr)).2, charpolyRev, charpolyRev,
      Matrix.map_mul, Matrix.map_mul, ← Matrix.smul_mul, det_one_sub_mul_comm, Matrix.mul_smul]
variable {K : Type} [Field K] {l : ℕ} [Fact l.Prime] {r : ℕ}
end PadicSections.G.PurityGeneralLinear.Induction₄
