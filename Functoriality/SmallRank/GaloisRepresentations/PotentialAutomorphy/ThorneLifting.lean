import Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.CompatibleSystems
import Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.CyclotomicCharacterNorm
import Functoriality.SmallRank.Statements.AutomorphicRepresentations.CompatibleSystems
import Functoriality.SmallRank.GaloisRepresentations.Automorphy.BaseChangeLifting
import Functoriality.SmallRank.GaloisRepresentations.Basics.WeilDelignePurity
import Functoriality.SmallRank.GaloisRepresentations.Basics.SatakeClasses
import Functoriality.SmallRank.PadicHodgeTheory.TameInertiaWeights.EmbeddingsKrasner
import Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.IntegralPoints
open NumberField IsDedekindDomain Matrix Filter Topology
open scoped Pointwise Classical IntermediateField
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepresentationsGL.LB
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory LocalLiftingRing
variable {n l : ℕ} [Fact l.Prime]
theorem def_fld {k : Fld} {ρ : Rep n (Ql l)} (h : IsRepQ (Gal k) ρ) :
    ∃ E : Cf l, FiniteDimensional ℚ_[l] E ∧ ∀ g ∈ Gal k, ∀ a b, (ρ g).val a b ∈ E := by
  let j : Qb →+* Ql l := (IsAlgClosed.lift (R := ℚ) (S := Qb) (M := Ql l)).toRingHom
  have : CompactSpace (Gal k) := isCompact_iff_compactSpace.1 (isClosed_Gal k).isCompact
  have : Countable Qb := Cardinal.mk_le_aleph0_iff.1
    ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ Qb).trans (by simp))
  have hc : Continuous fun g : Gal k => (ρ g).val := h.2.domRestrict
  obtain ⟨y, h0, hy⟩ := nonempty_interior_of_iUnion_of_closed
    (f := fun y : Qb => {g : Gal k | ∀ a b, (ρ g).val a b ∈ ℚ_[l]⟮j y⟯}) (fun y => by
      simp only [Set.ofPred_forall]
      refine isClosed_iInter fun a => isClosed_iInter fun b => ?_
      have hcl : IsClosed (ℚ_[l]⟮j y⟯ : Set (Ql l)) :=
        @Submodule.closed_of_finiteDimensional _ _ _ _ _ _ _ _ _ _ ℚ_[l]⟮j y⟯.toSubalgebra.toSubmodule
          (IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _))
      exact hcl.preimage (hc.matrix_elem a b)) (Set.eq_univ_of_forall fun g => by
      obtain ⟨E, fd, hE⟩ := LarsenPink.fin_fld fun c : Fin n × Fin n => (ρ g).val c.1 c.2
      obtain ⟨y, rfl⟩ := LarsenPink.cofinal j E
      exact Set.mem_iUnion.2 ⟨y, fun a b => hE (a, b)⟩)
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover
    (fun x : Gal k => (fun g => x⁻¹ * g) ⁻¹' interior _)
    (fun x => isOpen_interior.preimage (by fun_prop))
    (fun g _ => Set.mem_iUnion.2 ⟨g * h0⁻¹, by simpa using hy⟩)
  obtain ⟨E, fd, hE⟩ := LarsenPink.fin_fld fun c : T × Fin n × Fin n => (ρ c.1).val c.2.1 c.2.2
  have := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ℚ_[l]) (j y))
  refine ⟨E ⊔ ℚ_[l]⟮j y⟯, inferInstance, fun g hg a b => ?_⟩
  obtain ⟨x, hx, h1⟩ := Set.mem_iUnion₂.1 (hT (Set.mem_univ ⟨g, hg⟩))
  have h2 := interior_subset h1
  have e : ρ g = ρ x * ρ (x⁻¹ * ⟨g, hg⟩ : Gal k) := by
    rw [← h.1 _ x.2 _ (Subtype.prop _)]; simp
  rw [e, Units.val_mul, Matrix.mul_apply]
  exact sum_mem fun c _ => mul_mem ((le_sup_left : E ≤ _) (hE (⟨x, hx⟩, a, c)))
    ((le_sup_right : _ ≤ E ⊔ _) (h2 c b))
theorem large (k : Fld) [NumberField k] : ∃ E : Cf l, FiniteDimensional ℚ_[l] E ∧ ∀ j : k →+* Ql l, ∀ a, j a ∈ E := by
  let b := Module.finBasis ℚ k
  obtain ⟨E, fd, h⟩ := LarsenPink.fin_fld fun c : (k →+* Ql l) × Fin _ => c.1 (b c.2)
  refine ⟨E, fd, fun j a => ?_⟩
  rw [← b.sum_repr a, map_sum]
  exact sum_mem fun i _ => by
    rw [map_rat_smul, Rat.smul_def]; exact mul_mem (SubfieldClass.ratCast_mem E _) (h (j, i))
theorem ex_sup {I : Type} [Finite I] {E : I → Cf l} (h : ∀ i, FiniteDimensional ℚ_[l] (E i)) :
    ∃ E' : Cf l, FiniteDimensional ℚ_[l] E' ∧ ∀ i, E i ≤ E' := ⟨⨆ i, E i, inferInstance, le_iSup E⟩
end AutomorphicRepresentationsGL.LB
