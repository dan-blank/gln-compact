import Functoriality.SmallRank.Assembly.GaloisComparison.ReducedHypotheses
import Functoriality.SmallRank.GaloisRepresentations.LiftingRings.PowerSeriesCriterion

open scoped NumberField Matrix TensorProduct Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphyLiftingStatement.World

namespace GaloisComparison
variable {m l : ℕ} [Fact l.Prime] {H : Subgroup G}

theorem fld_of_nhds {S : Set G} (h : S ∈ 𝓝[H] (1 : G)) :
    ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ H, g ∈ Gal N → g ∈ S := by
  obtain ⟨U, hU, hs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 h
  obtain ⟨N, hN, h⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb _).1 hU
  exact ⟨N, hN, fun g a b => hs ⟨h b, a⟩⟩

theorem loc_ker {ρ : Rep m (Ol l)} (h : IsRep H ρ) :
    ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ H, g ∈ Gal N → red ρ g = 1 := by
  have hc := h.2.continuousWithinAt H.one_mem
  have h1 : (gen ρ 1).val = 1 := by rw [h.1.gen.one]; rfl
  have hU : {X : Matrix (Fin m) (Fin m) (Ql l) | ∀ i j, ‖X i j - (1 : Matrix _ _ (Ql l)) i j‖ < 1}
      ∈ nhds (gen ρ 1).val := by
    refine IsOpen.mem_nhds ?_ (by simp [h1])
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_lt (by fun_prop) continuous_const
  obtain ⟨N, hN, hs⟩ := fld_of_nhds (hc hU)
  refine ⟨N, hN, fun g hg hg' => ?_⟩
  ext i j
  have h2 : (ρ g).val i j - (1 : Matrix _ _ (Ol l)) i j ∈ IsLocalRing.maximalIdeal (Ol l) := by
    rw [Valuation.mem_maximalIdeal_iff]
    have := hs g hg hg' i j
    rw [← PadicAlgCl.valuation_coe] at this
    convert (show _ < (1 : NNReal) from by exact_mod_cast this) using 2
    by_cases hij : i = j <;> simp [gen, Matrix.one_apply, hij]
  have h3 := (IsLocalRing.residue_eq_zero_iff _).2 h2
  rw [map_sub, sub_eq_zero] at h3
  simpa [red, Matrix.one_apply, apply_ite] using h3

end GaloisComparison
