import ArtinConjecture.AllFieldsProofs.PadicGroups.TriangularLevelData.TriangularFactorisation
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Filter
open AdelicSymplecticBasics (Pl Fv toV)
open scoped Topology
open ArtinAllFieldsProofs.P3_11
noncomputable section
namespace ArtinAllFieldsLemmas.TriangularLevelData

variable {E : Type} [Field E] [NumberField E] {N p b : ℕ}

theorem cmp_loc (w : Pl E) (x : GL (Fin N) (Fv E w)) : ArithmeticGroupCohomology.localComponentGL w (ArithmeticGroupCohomology.localToAdelicGL w x) = x :=
  Units.ext (Matrix.ext fun _ _ => AutomorphicRepresentationsGL.ev_update_self _ _ _)

theorem cmp_loc_ne {w w' : Pl E} (h : w' ≠ w) (x : GL (Fin N) (Fv E w)) :
    ArithmeticGroupCohomology.localComponentGL w' (ArithmeticGroupCohomology.localToAdelicGL w x) = 1 :=
  Units.ext (Matrix.ext fun a b => (AutomorphicRepresentationsGL.ev_update_ne h _ _).trans (by simp [one_apply, apply_ite (AutomorphicRepresentationsGL.ev w')]))

theorem glue (S : Finset (Pl E)) (x : ∀ w : Pl E, GL (Fin N) (Fv E w)) :
    ∃ g : GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E), (∀ w ∈ S, ArithmeticGroupCohomology.localComponentGL w g = x w) ∧ ∀ w ∉ S, ArithmeticGroupCohomology.localComponentGL w g = 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, fun w hw => by simp at hw, fun w _ => map_one _⟩
  | insert v S hv ih =>
    obtain ⟨g, h1, h2⟩ := ih
    refine ⟨ArithmeticGroupCohomology.localToAdelicGL v (x v) * g, fun w hw => ?_, fun w hw => ?_⟩
    · rcases Finset.mem_insert.1 hw with rfl | hw
      · rw [map_mul, cmp_loc, h2 _ hv, mul_one]
      · rw [map_mul, cmp_loc_ne (fun (h : w = v) => hv (by rwa [h] at hw)), one_mul, h1 w hw]
    · rw [Finset.mem_insert, not_or] at hw
      rw [map_mul, cmp_loc_ne hw.1, one_mul, h2 w hw.2]

theorem exists_small [Fact p.Prime] : ∃ x : AutomorphicRepresentationsGL.FiniteAdeles₄ E, Tendsto (fun l : ℕ => x ^ l) atTop (𝓝 0) ∧
    ∀ w : Pl E, ((p : 𝓞 E) ∈ w.asIdeal → AutomorphicRepresentationsGL.ev w x = (p : Fv E w)) := by
  classical
  let y : ∀ w : Pl E, Fv E w := fun w => if (p : 𝓞 E) ∈ w.asIdeal then (p : Fv E w) else 0
  have hy : ∀ w, ‖y w‖ < 1 := fun w => by
    simp only [y]; split_ifs with h
    exacts [norm_p h, by simp]
  let f : {u : ∀ w : Pl E, Fv E w // ∀ w, ‖u w‖ ≤ 1} → AutomorphicRepresentationsGL.FiniteAdeles₄ E := fun u =>
    AutomorphicRepresentationsGL.FiniteAdeles₄.mk' u.1 (Eventually.of_forall u.2)
  have hf : Continuous f := AutomorphicRepresentationsGL.continuous_finiteAdeles_of_components₃ ∅ (fun u w _ => by simpa [f] using u.2 w)
    (fun w => by simpa [f] using (continuous_apply w).comp' continuous_subtype_val)
  refine ⟨f ⟨y, fun w => (hy w).le⟩, ?_, fun w h => by simp [f, y, h]⟩
  let z : ℕ → {u : ∀ w : Pl E, Fv E w // ∀ w, ‖u w‖ ≤ 1} := fun l =>
    ⟨fun w => y w ^ l, fun w => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hy w).le⟩
  have hz : Tendsto z atTop (𝓝 ⟨0, fun w => by simp⟩) :=
    tendsto_subtype_rng.2 (tendsto_pi_nhds.2 fun w => tendsto_pow_atTop_nhds_zero_of_norm_lt_one (hy w))
  have e0 : f ⟨0, fun w => by simp⟩ = 0 := AutomorphicRepresentationsGL.ext_ev fun w => by simp [f]
  have h := (hf.tendsto _).comp hz
  rw [e0] at h
  refine h.congr fun l => AutomorphicRepresentationsGL.ext_ev fun w => ?_
  simp [f, z]

end ArtinAllFieldsLemmas.TriangularLevelData
