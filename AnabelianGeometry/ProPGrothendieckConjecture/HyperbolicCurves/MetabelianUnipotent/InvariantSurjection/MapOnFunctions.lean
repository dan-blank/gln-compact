import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Propositions.IsolatedRows
import ForMathlib.Compatibility.MemLp
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.CurveMaps.MapOnFunctions

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
section
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.SurfaceActionLimitTower.GeometricIsomorphismCriterion ProPGrothendieck.MarkedLine
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
theorem exists_linear_retraction_padicComplex : ∃ τ : ℂ_[p] →ₗ[Qb p] Qb p, ∀ a : Qb p, τ a = a := by
  obtain ⟨τ, h⟩ := (Algebra.linearMap (Qb p) ℂ_[p]).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap (Qb p) ℂ_[p]).injective)
  exact ⟨τ, LinearMap.congr_fun h⟩
variable [CompactSpace Q] [TotallyDisconnectedSpace Q] {n : ℕ} {x : Fin n → Q} (fr : Fr p ⊤ x)
include fr
theorem dense_closure_range_generators₂ : Dense (Subgroup.closure (Set.range x) : Set Q) := fun a =>
  closed_induction_on_generators₂ fr (· ∈ (Subgroup.closure (Set.range x)).topologicalClosure) ((Subgroup.isClosed_topologicalClosure _).preimage continuous_subtype_val) (one_mem _)
    (fun i => Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨i, rfl⟩)) (fun _ _ _ _ => mul_mem) (fun _ _ => inv_mem) a trivial
theorem card_le_of_linearIndependent_homs {r : ℕ} (m : Fin r → Q → Qb p) (li : LinearIndependent (Qb p) m) (c : ∀ i, Continuous (m i)) (d : ∀ i x y, m i (x * y) = m i x + m i y) : r ≤ n := by
  have := (Fintype.linearIndependent_iff (v := fun i => m i ∘ x).2 fun t e => Fintype.linearIndependent_iff.1 li t (funext fun u => (algebraMap (Qb p) ℂ_[p]).injective <| by
    have := cocycle_ext_on_generators₂ fr (Zc_of_continuous_additive (m := ∑ i, t i • m i) (by rw [Finset.sum_fn]; exact continuous_finsetSum _ fun i _ => (c i).const_smul (t i)) fun x y => by simp [d, mul_add, Finset.sum_add_distrib])
      (d1_zero ⊤) (fun j => by rw [show (∑ i, t i • m i) (x j) = 0 by simpa using congrFun e j]; rfl) u trivial
    exact this.trans (map_zero _).symm)).fintype_card_le_finrank
  simpa using this
theorem exists_dual_basis_homs : ∃ l : Fin n → MetabelianPolynomialFunctions (Qb p) Q, (∀ i, Ad' (l i)) ∧ (∀ i j, (l i).1 (x j) = if i = j then 1 else 0) ∧
    ∀ m, NodalCurveWithGroup.IsCharacterCocyclePair (p := p) ⊤ 1 m → ∀ u, m u = ∑ i, ((l i).1 u : ℂ_[p]) * m (x i) := by
  obtain ⟨τ, hτ⟩ := exists_linear_retraction_padicComplex (p := p)
  have : ∀ i, ∃ l : MetabelianPolynomialFunctions (Qb p) Q, Ad' l ∧ ∀ j, l.1 (x j) = if i = j then 1 else 0 := fun i => by
    obtain ⟨ψ, c, z, -, a, b⟩ := exists_character_cocycle_comp_generators_eq fr 1 (fun j => ((if i = j then 1 else 0 : Qb p) : ℂ_[p])) (by simp)
    obtain rfl : ψ = 1 := funext fun u => (cocycle_eq_on_of_eq_on_generators fr (e1_z0 z) (d1_zero ⊤) (fun j => ⟨congrFun a j, rfl⟩) u trivial).1
    obtain ⟨w, e, -⟩ := exists_linearMap_comp_constantExtensionPoint (hom_mem_constantExtensionSpan (Set.finite_range x) (dense_closure_range_generators₂ fr) z) τ
    exact ⟨w, fun u v => by simp [e, (z.2.2.2 u trivial v trivial).2], fun j => (congrFun e _).trans ((congrArg τ (congrFun b j)).trans (hτ _))⟩
  choose l a b using this
  refine ⟨l, a, b, fun m z u => (cocycle_ext_on_generators₂ fr z (e1_sum (d1_zero ⊤) (fun i => Zc_of_continuous_additive (Po_continuous (l i)) (a i)) (m ∘ x)) (fun j => ?_) u trivial).trans (by simp [mul_comm])⟩
  simp [b, PadicComplex.coe_eq, apply_ite]
end
open PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {P Q : Type} [Group P] [TopologicalSpace P] [Group Q] [TopologicalSpace Q]
variable (φ : P → MetabelianPolynomialFunctions (Qb p) Q →ₐ[Qb p] Qb p)
variable [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] {n : ℕ} {x : Fin n → Q} (fr : Fr p ⊤ x) {φ} (mu : ∀ x y, IsUnipotentPointProduct (φ x) (φ y) (φ (x * y))) (cφ : ∀ f, Continuous (φ · f))
include fr mu cφ
variable {A₀ : Cu X P} {A : Cu X Q} {M M' : IntermediateField (Qb p) X.Ω} {h : ProPGrothendieck.Ge M →* P} {h' : ProPGrothendieck.Ge M' →* Q} (j₀ : A₀.J = X.PointwiseFixingSubgroup M) (i₀ : InducesGroupMap A₀.J A₀.π .refl h)
  (j : A.J = X.PointwiseFixingSubgroup M') (i : InducesGroupMap A.J A.π .refl h')
  (I : ∃ S : Finset X.Ω, ∀ (s : X.Ω ≃ₐ[ℚ_[p]] X.Ω) (κ : MulAut P) (κ' : MulAut Q), (∀ x ∈ S, s x = x) → (∀ u : ProPGrothendieck.Ge M, ∃ v : ProPGrothendieck.Ge M, (∀ x, v.1 (s x) = s (u.1 x)) ∧ h v = κ (h u)) →
    (∀ u : ProPGrothendieck.Ge M', ∃ v : ProPGrothendieck.Ge M', (∀ x, v.1 (s x) = s (u.1 x)) ∧ h' v = κ' (h' u)) → ∃ γ, ∀ x, ∃ w d, (∀ f f', f'.1 = f.1 ∘ κ' → w f = φ x f') ∧ IsUnipotentPointProduct (φ (κ x)) γ d ∧ IsUnipotentPointProduct γ w d)
include j₀ i₀ j i I
end ProPGrothendieck.HyperbolicCurves
