import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OpenImageStatements
import AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.ConstantExtension.Part01
import AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.TowerGaloisTheory

noncomputable section
namespace ProPGrothendieck.OpenSubgroupCriterionFirstCase
open Polynomial ProPGrothendieck.SurfaceActionWeightCriterion
section
variable {K Q : Type} [Field K] [Group Q] (af : Q →* RingAut K) (h : ∀ z, (Set.range fun d => af d z).Finite)
include h
theorem exists_polynomial_coeff_eq_finite_orbit (B : Finset K) : ∃ f : K[X], (∀ z ∈ B, ∃ n, f.coeff n = z) ∧ (Set.range fun d => f.map (af d : K →+* K)).Finite := by
  classical
  induction B using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | insert b B _ ih =>
    obtain ⟨f, a, c⟩ := ih
    refine ⟨f * X + C b, fun z m => ?_, (Set.Finite.image2 (fun g y => g * X + C y) c (h b)).subset ?_⟩
    · rcases Finset.mem_insert.1 m with rfl | m
      · exact ⟨0, by simp⟩
      · obtain ⟨n, e⟩ := a z m
        exact ⟨n + 1, by simp [e]⟩
    · rintro _ ⟨d, rfl⟩
      exact ⟨_, ⟨d, rfl⟩, _, ⟨d, rfl⟩, by simp⟩
theorem exists_finite_invariants_detecting_orbit (B : Finset K) : ∃ A : Finset K, (∀ z ∈ A, ∀ d, af d z = z) ∧ ∀ τ : RingAut K, (∀ z ∈ A, τ z = z) → ∃ d, ∀ z ∈ B, τ z = af d z := by
  classical
  obtain ⟨f, a, c⟩ := exists_polynomial_coeff_eq_finite_orbit af h B
  let P : K[X][X] := ∏ g ∈ c.toFinset, (X - C g)
  have hP : ∀ t : K →+* K, P.map (mapRingHom t) = ∏ g ∈ c.toFinset, (X - C (g.map t)) := fun t => by simp [P, Polynomial.map_prod]
  have mm : ∀ d e (g : K[X]), (g.map (af e : K →+* K)).map (af d : K →+* K) = g.map (af (d * e) : K →+* K) := fun d e g => by
    rw [Polynomial.map_map, map_mul]
    rfl
  have m1 : ∀ g : K[X], g.map (af 1 : K →+* K) = g := fun g => by
    rw [map_one]
    exact Polynomial.map_id
  have inv : ∀ d, P.map (mapRingHom (af d : K →+* K)) = P := fun d => by
    rw [hP]
    refine Finset.prod_nbij' (fun g => g.map (af d : K →+* K)) (fun g => g.map (af d⁻¹ : K →+* K)) ?_ ?_ (fun g _ => ?_) (fun g _ => ?_) fun _ _ => rfl
    · intro g m
      obtain ⟨e, rfl⟩ := c.mem_toFinset.1 m
      exact c.mem_toFinset.2 ⟨_, (mm d e f).symm⟩
    · intro g m
      obtain ⟨e, rfl⟩ := c.mem_toFinset.1 m
      exact c.mem_toFinset.2 ⟨_, (mm d⁻¹ e f).symm⟩
    · rw [mm, inv_mul_cancel, m1]
    · rw [mm, mul_inv_cancel, m1]
  refine ⟨P.support.biUnion fun n => (P.coeff n).support.image (P.coeff n).coeff, fun z m d => ?_, fun τ hτ => ?_⟩
  · obtain ⟨n, -, m⟩ := Finset.mem_biUnion.1 m
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 m
    simpa using congrArg (fun R : K[X][X] => (R.coeff n).coeff l) (inv d)
  · have e : P.map (mapRingHom (τ : K →+* K)) = P := by
      ext n l
      rw [coeff_map, coe_mapRingHom, coeff_map]
      by_cases z : (P.coeff n).coeff l = 0
      · rw [z, map_zero]
      · exact hτ _ (Finset.mem_biUnion.2 ⟨n, mem_support_iff.2 fun y => z (by simp [y]), Finset.mem_image_of_mem _ (mem_support_iff.2 z)⟩)
    have r : P.eval (f.map (τ : K →+* K)) = 0 := by
      rw [← e, hP, eval_prod]
      exact Finset.prod_eq_zero (c.mem_toFinset.2 ⟨1, m1 f⟩) (by simp)
    rw [eval_prod, Finset.prod_eq_zero_iff] at r
    obtain ⟨g, m, r⟩ := r
    obtain ⟨d, rfl⟩ := c.mem_toFinset.1 m
    rw [eval_sub, eval_X, eval_C, sub_eq_zero] at r
    refine ⟨d, fun z m => ?_⟩
    obtain ⟨n, rfl⟩ := a z m
    simpa using congrArg (fun g : K[X] => g.coeff n) r
end
end ProPGrothendieck.OpenSubgroupCriterionFirstCase
