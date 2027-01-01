import Mathlib
import ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing
namespace ArtinSoluble.L.Multivectors.Germ
open Iwasawa IsLocalRing TensorProduct Polynomial
variable {p : ℕ} [Fact p.Prime] {S S₂ A A₂ T T₁ T₂ R k : Type} [CommRing S] [CommRing S₂] [CommRing A] [CommRing A₂] [CommRing T] [CommRing T₁]
  [CommRing T₂] [CommRing R] [Field k]

theorem isLocalHom_of_finite [IsLocalRing T] [IsLocalRing T₂] {q : T →+* T₂} (fin : q.Finite) : IsLocalHom q :=
  ⟨fun _ u => by_contra fun n => (eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal' q fin.to_isIntegral (maximalIdeal _))).ge n u⟩

theorem isPoint_of_finite {A : Type} [NormedCommRing A] [IsLocalRing T] [IsLocalRing T₂] [IsNoetherianRing T₂] {q : T →+* T₂} (fin : q.Finite)
    {ι : T₂ →+* A} (h : IsPoint (ι.comp q)) : IsPoint ι := by
  obtain ⟨M, ρ, ρ0, ρ1, h⟩ := h
  have M0 : 0 ≤ M := by simpa using h 0 0 (zero_mem _)
  obtain ⟨e, le⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (I := maximalIdeal T₂) (J := (maximalIdeal T).map q) (by
    rw [Ideal.radical_eq_sInf]
    refine le_sInf fun P ⟨le, pr⟩ => (eq_maximalIdeal (Ideal.isMaximal_of_isIntegral_of_isMaximal_comap' q fin.to_isIntegral P ?_)).ge
    rw [← (maximalIdeal.isMaximal T).eq_of_le (pr.comap q).ne_top (Ideal.map_le_iff_le_comap.1 le)]; infer_instance) (IsNoetherian.noetherian _)
  obtain ⟨r, r1, r0, hr⟩ := ((lt_mem_nhds one_pos).and (((continuous_pow (e + 1)).tendsto' (1 : ℝ) 1 (one_pow _)).eventually_const_le ρ1)).exists_lt
  algebraize [q]
  obtain ⟨n, b, hb⟩ := Module.Finite.exists_fin (R := T) (M := T₂)
  refine ⟨∑ i, M / r ^ (e + 1) * ‖ι (b i)‖, r, r0.le, r1, fun k a m => ?_⟩
  have : a ∈ maximalIdeal T ^ (k / (e + 1)) • Submodule.span T (.range b) := by
    rw [hb, Ideal.smul_top_eq_map, Ideal.map_pow]
    refine Ideal.pow_right_mono ((Ideal.pow_le_pow_right e.le_succ).trans le) _ ?_
    rw [← pow_mul]; exact Ideal.pow_le_pow_right (Nat.mul_div_le ..) m
  obtain ⟨c, hc, rfl⟩ := (Submodule.mem_ideal_smul_span_iff_exists_sum _ _ _).1 this
  rw [Finsupp.sum_fintype _ _ (by simp), Finset.sum_mul, map_sum]
  refine norm_sum_le_of_le _ fun i _ => ?_
  rw [Algebra.smul_def, map_mul, mul_right_comm]
  refine norm_mul_le_of_le ((h _ _ (hc i)).trans ?_) le_rfl
  grw [hr]
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_assoc, ← pow_succ, ← pow_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one r0.le r1.le (Nat.lt_mul_div_succ k e.succ_pos).le) M0

variable {O W G H U : Type} [CommRing O] [PComplete p O] [CommRing W] [PComplete p W] [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]
  [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p H] [Field U]

end ArtinSoluble.L.Multivectors.Germ
