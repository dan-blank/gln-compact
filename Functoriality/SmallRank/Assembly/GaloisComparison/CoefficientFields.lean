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

theorem flag_ker (hm : 1 ≤ m) {ρ : Rep m (Ol l)} {χ : G → (Ql l)ˣ} (h : IsRep H ρ)
    (hF : Flag H ρ χ) (hn : ∃ n : ℕ, 0 < n ∧ ∀ g ∈ H, χ g ^ n = 1) :
    ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ H, g ∈ Gal N → χ g = 1 := by
  obtain ⟨n, hn, hp⟩ := hn
  obtain ⟨hχ, X, hX⟩ := hF
  let o : Fin m := ⟨0, hm⟩
  let f : G → Ql l := fun g => (X.val * (gen ρ g).val * X⁻¹.val) o o
  have hf : ∀ g ∈ H, f g = χ g := fun g hg => by simpa [f, o] using (hX g hg).2 o
  have hc : ContinuousOn f H :=
    (by fun_prop : Continuous fun Y : Matrix (Fin m) (Fin m) (Ql l) =>
      (X.val * Y * X⁻¹.val) o o).comp_continuousOn h.2
  have hfin : {c : Ql l | c ^ n = 1 ∧ c ≠ 1}.Finite := by
    classical
    refine (Polynomial.nthRoots n (1 : Ql l)).toFinset.finite_toSet.subset fun c hc => ?_
    simpa [Polynomial.mem_nthRoots hn] using hc.1
  obtain ⟨N, hN, hs⟩ := fld_of_nhds (hc.continuousWithinAt H.one_mem
    (hfin.isClosed.isOpen_compl.mem_nhds (by simp [hf 1 H.one_mem, hχ.one])))
  refine ⟨N, hN, fun g a b => Units.ext (by_contra fun e => hs g a b ⟨?_, ?_⟩)⟩
  · rw [hf g a]; simpa using congrArg Units.val (hp g a)
  · rw [hf g a]; exact e

theorem flag_one {H' : Subgroup G} {ρ : Rep m (Ol l)} {χ : G → (Ql l)ˣ} (hF : Flag H ρ χ)
    (hH : H' ≤ H) (h1 : ∀ g ∈ H', χ g = 1) : Flag H' ρ 1 := by
  obtain ⟨-, X, hX⟩ := hF
  exact ⟨fun _ _ _ _ => by simp, X, fun g hg => by simpa [h1 g hg] using hX g (hH hg)⟩

end GaloisComparison
