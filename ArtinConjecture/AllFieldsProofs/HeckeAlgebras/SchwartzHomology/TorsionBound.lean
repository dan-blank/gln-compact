import ArtinConjecture.AllFieldsProofs.HeckeAlgebras.SchwartzHomology.AnnihilationStatement
set_option autoImplicit false
open scoped Pointwise TensorProduct Topology
open Filter NumberField IsDedekindDomain
noncomputable section
namespace ArtinAllFieldsLemmas.SchwartzHomologyAnnihilation

variable {E : CharactersWithLocalConditions.Fld} [NumberField E] {N : ℕ}

open Classical in
def atP (p : ℕ) (a : AutomorphicRepresentationsGL.FiniteAdeles₄ E) : AutomorphicRepresentationsGL.FiniteAdeles₄ E :=
  ⟨fun w => if (p : 𝓞 E) ∈ w.asIdeal then AutomorphicRepresentationsGL.ev w a else 1, by
    filter_upwards [a.2] with w h
    split_ifs
    · exact h
    · exact one_mem _⟩

open Classical in
theorem ev_componentAtP (p : ℕ) (a : AutomorphicRepresentationsGL.FiniteAdeles₄ E) (w : AdelicSymplecticBasics.Pl E) :
    AutomorphicRepresentationsGL.ev w (atP p a) = if (p : 𝓞 E) ∈ w.asIdeal then AutomorphicRepresentationsGL.ev w a else 1 := rfl

open Classical in
theorem exists_isDiagPowersAtP (p : ℕ) [Fact p.Prime] : ∃ t : ArithmeticGroupCohomology.GLa E N, ArtinAllFieldsProofs.P3_11.GLIwahoriLevelData.IsDiagPowersAtP p t := by
  set d : Fin N → AutomorphicRepresentationsGL.FiniteAdeles₄ E := fun j => atP p (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) ((p : E) ^ ((j : ℕ) + 1)))
  set d' : Fin N → AutomorphicRepresentationsGL.FiniteAdeles₄ E := fun j => atP p (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) ((p : E) ^ ((j : ℕ) + 1))⁻¹)
  have hd : ∀ j, d j * d' j = 1 := fun j => AutomorphicRepresentationsGL.ext_ev fun w => by
    simp only [map_mul, map_one, d, d', ev_componentAtP]
    split_ifs
    · rw [← map_mul, ← map_mul, mul_inv_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)),
        map_one, map_one]
    · exact one_mul 1
  have hd' : ∀ j, d' j * d j = 1 := fun j => by rw [mul_comm]; exact hd j
  refine ⟨⟨Matrix.diagonal d, Matrix.diagonal d', by simp [hd], by simp [hd']⟩, fun w => ⟨fun h => ?_, fun h => ?_⟩⟩
  · show (Matrix.diagonal d).map (AutomorphicRepresentationsGL.ev w) = _
    rw [Matrix.diagonal_map (map_zero _)]
    congr 1
    funext j
    simp [d, ev_componentAtP, h]
  · refine Units.ext ?_
    show (Matrix.diagonal d).map (AutomorphicRepresentationsGL.ev w) = 1
    rw [Matrix.diagonal_map (map_zero _), ← Matrix.diagonal_one]
    congr 1
    funext j
    simp [d, ev_componentAtP, h]

open Classical in
theorem tors_bound {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (a : O) (ha : ¬ IsUnit a)
    (H : Type) [AddCommGroup H] [Module O H] [Module.Finite O H] :
    ∃ c : ℕ, ∀ y : H, (∃ r : O, r ≠ 0 ∧ r • y = 0) → a ^ c • y = 0 := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨s, hs⟩ : (Submodule.torsion O H).FG := IsNoetherian.noetherian _
  have h1 : ∀ y ∈ s, ∃ r : O, r ≠ 0 ∧ r • y = 0 := fun y hy => by
    obtain ⟨r, hr⟩ := hs ▸ Submodule.subset_span (R := O) hy
    exact ⟨r, nonZeroDivisors.ne_zero r.2, hr⟩
  choose r hr0 hry using h1
  have hR : (∏ y ∈ s.attach, r y.1 y.2) ≠ 0 := Finset.prod_ne_zero_iff.2 fun y _ => hr0 _ _
  obtain ⟨c, u, hc⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hR hϖ
  refine ⟨c, fun y hy => ?_⟩
  obtain ⟨k, hk⟩ : (∏ y ∈ s.attach, r y.1 y.2) ∣ a ^ c := by
    rw [hc, Units.mul_left_dvd]
    refine pow_dvd_pow_of_dvd ?_ c
    have hm : a ∈ IsLocalRing.maximalIdeal O := ha
    rwa [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton] at hm
  have hy' : y ∈ Submodule.span O (s : Set H) := by
    obtain ⟨r₀, h0, h⟩ := hy
    rw [hs]
    exact ⟨⟨r₀, mem_nonZeroDivisors_of_ne_zero h0⟩, h⟩
  clear hy
  induction hy' using Submodule.span_induction with
  | mem z hz =>
    rw [hk, ← Finset.mul_prod_erase _ _ (Finset.mem_attach s ⟨z, hz⟩)]
    rw [mul_assoc, mul_comm, mul_smul, hry, smul_zero]
  | zero => exact smul_zero _
  | add u v _ _ hu hv => simp_all
  | smul o u _ hu => rw [smul_comm, hu, smul_zero]

end ArtinAllFieldsLemmas.SchwartzHomologyAnnihilation
