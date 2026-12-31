import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.InvariantSurjection.WeightOneClasses.Defs
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Parts.Part01
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.CurveMaps.InducedGroupMap

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Pointwise
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {P Q : Type} [Group P] [TopologicalSpace P] [Group Q] [TopologicalSpace Q] {A₀ : Cu X P} {A : Cu X Q}
  {u : (Q → ℂ_[p]) → P → ℂ_[p]} {n : ℕ} {l : Fin n → Q → ℂ_[p]} {g : Fin n → X.Ω}
variable [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] (hp : p ≠ 2)
include hp
theorem isInjectiveLinearOnHoms_map_sum (q : IsInjectiveLinearOnHoms A₀ A u) {I : Type} (T : Finset I) {l : I → Q → ℂ_[p]} (z : ∀ i, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 (l i)) (b : I → ℂ_[p]) : u (∑ i ∈ T, b i • l i) = ∑ i ∈ T, b i • u (l i) := by
  induction T using Finset.cons_induction with
  | empty => simpa using (q.1 0 (d1_zero _)).2.2 1 0 (d1_zero _)
  | cons i T _ o => rw [Finset.sum_cons, Finset.sum_cons, (q.1 _ (z i)).2.2 _ _ (cocycle_finset_sum_and_form_sum (A := A) hp co_holds ⊤ T z b).1, o]
theorem eventually_exists_galois_action (tg : A.IsProPGroupOfCurve₂) : HoldsNearIdentity₃ X fun s => ∃ κ, A.IsCompatibleAutomorphismPair s κ ∧ ∀ u, u⁻¹ * κ u ∈ (⊤ : Subgroup Q) := ((galoisActionAndLayers_holds p X hp _ A tg).2.2.1 ⊤).1
theorem weight_map_of_isInjectiveLinearOnHoms (tg : A.IsProPGroupOfCurve₂) (q : IsInjectiveLinearOnHoms A₀ A u) {k : ℕ} {l : Q → ℂ_[p]} (w : A.HasWeight₂ ⊤ k l) : A₀.HasWeight₂ ⊤ k (u l) := by
  refine ⟨(q.1 l w.1).1, nearOne_mono (nearOne_and (nearOne_and q.2 w.2) (eventually_exists_galois_action hp tg)) fun s ⟨⟨a, b⟩, κ, c, _⟩ μ d v _ => ?_⟩
  obtain ⟨k1, k2⟩ := a μ κ d c l w.1
  have := (q.1 (X.res s • l) (e1_gal _ w.1 fun u _ => (map_one (galoisRingHom₂ _)).symm)).2.2 (zC p (X.χ s) ^ k) 0 (d1_zero _)
  rw [add_zero, show u 0 = 0 by simpa using (q.1 0 (d1_zero _)).2.2 1 0 (d1_zero _), add_zero, k2, ← show l ∘ κ = zC p (X.χ s) ^ k • X.res s • l from funext fun v => b κ c v trivial, k1] at this
  exact congrFun this v
theorem wv_sum_smul_and_bz_eq_ev (h : ∀ i, A.HasWeight₂ ⊤ 1 (l i) ∧ A.Lw ⊤ (g i) ∧ ∀ V, A.bz 1 (l i) V = X.ev V (g i)) (a : Fin n → Qb p) :
    A.HasWeight₂ ⊤ 1 (∑ i, (a i : ℂ_[p]) • l i) ∧ ∀ V, A.bz 1 (∑ i, (a i : ℂ_[p]) • l i) V = X.ev V (∑ i, a i • g i) := by
  obtain ⟨z, b⟩ := cocycle_finset_sum_and_form_sum (A := A) hp co_holds ⊤ .univ (fun i => (h i).1.1) fun i => (a i : ℂ_[p])
  refine ⟨⟨z, nearOne_mono (nearOne_and (nearOne_forall fun i => (h i).1.2) (nearOne_forall fun i => nearOne_res_smul_eq (a i))) fun s o κ k u m => ?_⟩, fun V => ?_⟩
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [galois_smul_sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [o.1 i κ k u m, o.2 i]; ring
  · rw [b, (eval_sum_smul_of_mem V.2.1 a fun i => (h i).2.1.2.1 V).2]
    simp [(h _).2.2, PadicComplex.coe_eq, Algebra.smul_def]
theorem eq_zero_of_weight_one_of_form_eq_zero₂ (tg : A.IsProPGroupOfCurve₂) {c} (w : A.HasWeight₂ ⊤ 1 c) (z : A.bz 1 c = 0) : c = 0 := by
  obtain ⟨m, n, e, l, G, li, lw, he, hl, un⟩ := weightsZeroAndOne_holds p X hp _ A tg ⟨⊤, Subgroup.normal_top⟩
  obtain ⟨b, hb⟩ := exists_eq_sum_mul_of_wv hp (eventually_exists_galois_action hp tg) (fun i => (he i).1) (fun i => (hl i).1) un w
  have s := (cocycle_finset_sum_and_form_sum (A := A) hp co_holds ⊤ .univ (fun i => (hl i).1.1) b).2
  rw [show ∑ i, b i • l i = c from funext fun u => by simpa using (hb u trivial).symm, z] at s
  have := coefficient_eq_zero_of_values_sum_eq_zero hp A li (fun i => ((lw _).2 (Submodule.subset_span ⟨i, rfl⟩)).2.1) b fun V => by simpa [(hl _).2] using (congrFun s V).symm
  exact funext fun u => by simp [hb u trivial, this]
variable (A) in
theorem exists_weight_one_basis_lifting_forms (tg : A.IsProPGroupOfCurve₂) : ∃ (n : ℕ) (l : Fin n → Q → ℂ_[p]) (g : Fin n → X.Ω), LinearIndependent (Qb p) g ∧ (∀ f, A.Lw ⊤ f ↔ f ∈ Submodule.span (Qb p) (Set.range g)) ∧
    (∀ i, A.HasWeight₂ ⊤ 1 (l i) ∧ A.Lw ⊤ (g i) ∧ ∀ V, A.bz 1 (l i) V = X.ev V (g i)) ∧ (∀ c, A.HasWeight₂ ⊤ 1 c → ∃ b : Fin n → Qb p, c = ∑ i, (b i : ℂ_[p]) • l i) ∧
    ((∀ l, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l → A.bz 1 l = 0 → l = 0) → ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 c → ∃ b : Fin n → ℂ_[p], c = ∑ i, b i • l i) := by
  obtain ⟨m, n, e, l, g, li, sp, he, hl, un⟩ := weightsZeroAndOne_holds p X hp _ A tg ⟨⊤, Subgroup.normal_top⟩
  refine ⟨n, l, g, li, sp, fun i => ⟨(hl i).1, (sp _).2 (Submodule.subset_span ⟨i, rfl⟩), (hl i).2⟩, fun c w => (exists_eq_sum_of_wv hp (eventually_exists_galois_action hp tg) (fun i => (he i).1) (fun i => (hl i).1) un w).imp
    fun b k => funext fun u => by simpa using k u, fun inj c z => ?_⟩
  obtain ⟨⟨a, b⟩, k, -⟩ := un c z
  exact ⟨b, funext fun u => by simpa [fun i => inj _ (he i).1.1 (he i).2] using k u trivial⟩
variable {r : ℕ} {x : Fin (r + 1) → Q}
variable [IsTopologicalGroup P] [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P]
end
end ProPGrothendieck.HyperbolicCurves
