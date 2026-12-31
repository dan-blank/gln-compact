import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Propositions.CohomologyCoordinates
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.InvariantSurjection.LineGerms
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.ScalarCommutators.NontrivialCocycles

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion
open scoped Matrix commutatorElement
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {r : ℕ} {x : Fin (r + 1) → Q}
theorem scalar_on_family_of_generic {O : Subgroup Q} (H : dp_H p O x) (r1 : 1 ≤ r) {n : MulAut Q} (t : IsTrivialOnHoms p O n) {R G : CharacterSpace₂ p O → Prop} (den : ∀ φ ∈ AnalyticFunctionAlgebra₂ p O, (∀ ψ, G ψ → φ ψ = 0) → ∀ ψ, R ψ → φ ψ = 0)
    (h : ∀ ψ, G ψ → ∃ a : ℂ_[p], ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair O ψ.1 c → CharacterCochainCondition O ψ.1 (c ∘ n - a • c)) (ψ) (d : R ψ) : ∃ a : ℂ_[p], ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair O ψ.1 c → CharacterCochainCondition O ψ.1 (c ∘ n - a • c) := by
  have nx := fun i => (H.ch n t.1 _).2 (H.U.1 i)
  by_cases e : ∀ i, ψ.1 (x i) = 1
  · have o : ∀ u ∈ O, ψ.1 u = 1 := fun u m => sub_eq_zero.1 (dp_ext H.U (dp_bd ψ.2.1) ψ.2.1 (fun i => by simp [e]) m)
    refine ⟨1, fun c z => ⟨0, fun u m => ?_⟩⟩
    simpa [sub_eq_zero] using t.2 c ⟨continuousOn_const, z.2.1, rfl, fun a k b l => ⟨by simp, by simpa [o a k] using (z.2.2.2 a k b l).2⟩⟩ u m
  obtain ⟨i, e⟩ := not_forall.1 e
  have : Nontrivial (Fin (r + 1)) := Fin.nontrivial_iff_two_le.2 (by omega)
  obtain ⟨k, ki⟩ := exists_ne i
  let D : Fin (r + 1) → CharacterSpace₂ p O → ℂ_[p] := fun j => (fun ψ => ψ.1 (x j)) - 1
  let E : (Fin (r + 1) → ℂ_[p]) → Fin (r + 1) → CharacterSpace₂ p O → ℂ_[p] := fun w j ψ => ec O x ψ.1 w (n (x j))
  let ν := D i * E (Pi.single k 1) k - D k * E (Pi.single k 1) i
  have dm : ∀ j, D j ∈ AnalyticFunctionAlgebra₂ p O := fun j => sub_mem (H.W _) (one_mem _)
  have em : ∀ w j, E w j ∈ AnalyticFunctionAlgebra₂ p O := fun w j => cocycle_value_mem_analyticFunctionAlgebra H w (nx j)
  have nm : ν ∈ AnalyticFunctionAlgebra₂ p O := sub_mem (mul_mem (dm _) (em _ _)) (mul_mem (dm _) (em _ _))
  have K : ∀ w j, (D i * (D i * E w j - w j • ν) - D j * (D i * E w i - w i • ν)) ψ = 0 := fun w j => by
    refine den _ (sub_mem (mul_mem (dm _) (sub_mem (mul_mem (dm _) (em _ _)) ((AnalyticFunctionAlgebra₂ p O).smul_mem nm _))) (mul_mem (dm _) (sub_mem (mul_mem (dm _) (em _ _)) ((AnalyticFunctionAlgebra₂ p O).smul_mem nm _)))) (fun ξ o => ?_) ψ d
    obtain ⟨a, f⟩ := h ξ o
    have g : ∀ w, ∃ b, ∀ j, E w j ξ = a * w j + b * D j ξ := fun w => (f _ (H.U.2 _ w ξ.2.1).1).imp fun b l j => by
      have := l _ (H.U.1 j)
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, dp_val H.U ξ.2.1] at this
      exact eq_add_of_sub_eq' this
    obtain ⟨b, g1⟩ := g w
    obtain ⟨b', g2⟩ := g (Pi.single k 1)
    simp only [ν, Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, g1, g2, Pi.single_eq_same, Pi.single_eq_of_ne ki.symm]
    ring
  have n' : D i ψ ≠ 0 := sub_ne_zero.2 e
  refine ⟨ν ψ / D i ψ, fun c z => coboundary_of_proportional_on_basis H.U (by convert dp_lin 1 (ν ψ / D i ψ) (character_comp_of_isTrivialOnHoms H t ψ ▸ dp_comp H.ch t.1 z) z using 1; ext; simp) i e fun j => ?_⟩
  have l : ∀ j, c (n (x j)) = E (c ∘ x) j ψ := fun j => (H.U.2 _ _ ψ.2.1).2.2 c z rfl (nx j)
  have := K (c ∘ x) j
  change D i ψ * _ = D j ψ * _
  simp only [Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, l] at this ⊢
  field_simp
  linear_combination this
variable [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] {X : ClosedCurveField p} {A : Cu X Q}
theorem sd_near_one_of_set_commutators_scalar (H : dp_H p ⊤ x) (r1 : 1 ≤ r) (pr : ∀ φ ∈ AnalyticFunctionAlgebra₂ p ⊤, ∀ φ' ∈ AnalyticFunctionAlgebra₂ p ⊤, (∃ ψ, A.KillsWeightOneKernel ψ ∧ φ ψ ≠ 0) → (∀ ψ, A.KillsWeightOneKernel ψ → φ ψ * φ' ψ = 0) → ∀ ψ, A.KillsWeightOneKernel ψ → φ' ψ = 0) {D : Set (MulAut Q)} (t : ∀ g ∈ D, IsTrivialOnHoms p ⊤ g) (so : A.HoldsGenericallyOnSubdisc (AutomorphismSetConditionAt ⊤ x D))
    (sd : ∀ g ∈ D, ∀ k ∈ D, A.ActsByScalarsOnSubdisc ⁅g, k⁆) : ∃ N : OpenSubgroup Q, ∀ g ∈ D, (∀ u, u⁻¹ * g u ∈ N) → A.ActsByScalarsOnSubdisc g := by
  obtain ⟨δ, dL, ⟨ξ, d1, d2⟩, so⟩ := so
  have G : ∀ {ψ : CharacterSpace₂ p ⊤}, ψ.1 (x 0) ≠ 1 → scalarCommutatorHypotheses x ψ := fun {ψ} y => ⟨H.ch, H.U.1, sub_ne_zero.2 y, fun w => H.U.2 _ w ψ.2.1⟩
  have m : ∀ ψ, ∀ g ∈ D, g ∈ characterStabilizer₇ ψ := fun ψ g o => ⟨(t g o).1, character_comp_of_isTrivialOnHoms H (t g o) ψ⟩
  obtain ⟨N, hN⟩ := exists_openNormal_trace_ne_zero (G (so ξ d1 d2).1) r1 isOpen_univ
  refine ⟨N.toOpenSubgroup, fun g o c => ?_⟩
  obtain ⟨a, ha⟩ := dp_mat H (t g o)
  have ev : ∀ ψ, (normalizedActionMatrix x ψ g).trace = (ψ.1 (x 0) - 1)⁻¹ * a.trace.1 ψ := fun ψ => by rw [normalizedActionMatrix, Matrix.trace_smul, ← ha]; simp [Matrix.trace]
  have t0 := right_ne_zero_of_mul ((ev ξ).symm.trans_ne (hN g (m ξ g o) fun u => by
    have := inv_mem (c (g.symm u))
    rwa [mul_inv_rev, inv_inv, g.apply_symm_apply] at this))
  refine scalar_on_family_of_generic H r1 (t g o) (G := fun ψ => A.KillsWeightOneKernel ψ ∧ δ ψ ≠ 0 ∧ a.trace.1 ψ ≠ 0) (fun φ f z => pr _ a.trace.2 _ f ⟨ξ, d1, t0⟩
    (pr _ dL _ (mul_mem a.trace.2 f) ⟨ξ, d1, d2⟩ fun ψ d => ?_)) fun ψ ⟨d, y, z⟩ => ?_
  · rw [mul_eq_zero, mul_eq_zero, or_iff_not_imp_left, or_iff_not_imp_left]
    exact fun y w => z ψ ⟨d, y, w⟩
  have s := so ψ d y
  exact (mem_scalarActionSubgroup_iff (G s.1) (m ψ g o)).1 (scalarCommutator_key (G s.1) s (m ψ g o) ((ev ψ).trans_ne (mul_ne_zero (inv_ne_zero (G s.1).ne) z)) fun k w =>
    ⟨m ψ k w, (mem_scalarActionSubgroup_iff (G s.1) (mul_mem (mul_mem (mul_mem (m ψ k w) (m ψ g o)) (inv_mem (m ψ k w))) (inv_mem (m ψ g o)))).2 (sd k w g o ψ d)⟩)
theorem le_and_fo_ne_zero_of_rk_free (hp : p ≠ 2) (r1 : 1 ≤ r) (fr : Fr p ⊤ x) (tg : A.IsProPGroupOfCurve₂) {n : ℕ} (rk : A.HasRank₂ ⊤ (n + 1)) : n ≤ r ∧ ∀ l, A.HasCommonWeightOneKernel l → ∃ i, l (x i) ≠ 0 := by
  obtain ⟨β, b⟩ : ∃ β : (Fin (r + 1) → ℂ_[p]) →ₗ[ℂ_[p]] A.P → ℂ_[p], ∀ {l}, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l → A.bz 1 l = β (l ∘ x) :=
    ⟨(Matrix.of (A.yv ⊤ x 1)).mulVecLin, fun z => funext fun V => (rowsStatement_holds p X hp Q A ⊤ r x r1 fr).2.1 _ _ V z⟩
  obtain ⟨m, m1, m2⟩ := rk
  refine ⟨?_, fun l fo => not_forall.1 fun o => m2.ne_zero 0 ?_⟩
  · simpa using (LinearIndependent.of_comp β (v := fun i => m i ∘ x) (by rwa [funext fun i => b (m1 i)] at m2)).fintype_card_le_finrank
  obtain ⟨_, _, E, L, G, -, -, he, hl, un⟩ := weightsZeroAndOne_holds p X hp _ A tg ⟨⊤, inferInstanceAs (⊤ : Subgroup Q).Normal⟩
  obtain ⟨a, ha, -⟩ := un _ (m1 0)
  have z : ∀ j u, L j u = 0 := fun j u => ((fo.2 u).1 (dp_ext (z3_H A hp r1 fr).U fo.1.1 (dp_z0 fo.1.1) o trivial)).2 _ (hl j).1 (hl j).1.1
  change A.bz 1 (m 0) = 0
  rw [b (m1 0), show m 0 ∘ x = ∑ j, a.1 j • E j ∘ x from funext fun k => by simp [ha _ trivial, z], map_sum]
  exact Finset.sum_eq_zero fun j _ => by rw [map_smul, ← b (he j).1.1, (he j).2, smul_zero]
end ProPGrothendieck.HyperbolicCurves
