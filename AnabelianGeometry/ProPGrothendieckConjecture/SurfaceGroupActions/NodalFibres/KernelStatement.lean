import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCoreStatements
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SmoothFibreTowers.Main
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LimitTower.TowerTheorems

noncomputable section
namespace ProPGrothendieck.NodalFibres
open Filter MvPolynomial Metric ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.C ProPGrothendieck.SurfaceActionLimitTower.J Classical
open scoped Pointwise Matrix IntermediateField
theorem edgesReadOnForms_of_padicInertiaDescription : FixedPointElementsNodalImage → NodalCurveFixedElements → NodalCurveReduction.DeepLayerStatement → NodalCurveReduction.InertiaAtMarkedPoint → NodalCurveReduction.NodalLayerExists → NodalCurveReduction.NodalLayerPointsFunctions → NodalCurveReduction.NodalLayerDegrees → NodalCurveReduction.NodalLayerChowForm → EdgesReadOnForms := by
  intro ha hn h1 h2 h3 h4 h5 h6 p _ Y G _ _ r h x S ρ F hF hz
  have H := fun l => (hz l).2.elim fun ω hω => fix_lev h1 h2 h3 h4 h5 h6 Y (r l) (x l) (hF.2 l).1 S ω (ρ l) (F l) hω
  have h2h : ∀ l, 2 ≤ h l := fun l => (hF.2 l).1.2.2.1.elim fun _ e => e.2.1
  suffices K : (∀ i l, r l (ed S i) ∈ SurfaceActionLimitTower.C.ProjectiveFixedPointElements (ρ l) (F l)) ∧ ∀ l q, r (l + 1) q ∈ SurfaceActionLimitTower.C.ProjectiveFixedPointElements (ρ (l + 1)) (F (l + 1)) → r l q = 1 ∨ ∃ i, isPowerOfConjModKer (r l) (ed S i) q by
    refine ⟨K.1, fun q q1 hq => ?_⟩
    by_contra hc
    have : ∀ i, ∃ l, ¬ isPowerOfConjModKer (r l) (ed S i) q := fun i => not_forall.1 fun a => hc ⟨i, exists_mem_closure_zpowers_conj hF.1 a⟩
    choose L hL using this
    obtain ⟨m, hm⟩ := exists_apply_ne_one_of_cf hF.1 q1
    obtain ⟨l, a, b⟩ := ((eventually_all.2 fun i => eventually_ker_le_ker_of_cf hF.1 (L i)).and (eventually_ker_le_ker_of_cf hF.1 m)).exists
    rcases K.2 l q (hq _) with e | ⟨i, e⟩
    exacts [hm (b e), hL i (isPowerOfConjModKer_mono (a i) e)]
  refine ⟨fun i l => ?_, fun l q hq => ?_⟩
  · obtain ⟨X, A, ω, cn, cq, bs, ch, -, -, ac, fx, -⟩ := H l
    obtain ⟨η, hη⟩ := fx i
    exact (ha _ X _ ω cn cq (h2h l) bs _ A _ _ _ ch ac).1 η hη
  · obtain ⟨X, A, ω, cn, cq, bs, ch, eu, dg, ac, -, st⟩ := H (l + 1)
    obtain ⟨⟨s0, -, ⟨x', -, sf⟩, e0, d0⟩, -, fr⟩ := hF.2 l
    obtain ⟨s1, -, -, e1, d1⟩ := (hF.2 (l + 1)).1
    let φ : G (l + 1) →* G l := (r (l + 1)).liftOfSurjective s1 ⟨r l, (hz l).1⟩
    have hφ : ∀ q, φ (r (l + 1) q) = r l q := fun q => MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _
    have sφ : Function.Surjective φ := fun γ => (s0 γ).elim fun q e => ⟨_, (hφ q).trans e⟩
    let t : (r l).ker →* G (l + 1) := (r (l + 1)).comp (r l).ker.subtype
    have hr : φ.ker = t.range := by
      ext γ
      obtain ⟨q, rfl⟩ := s1 γ
      rw [MonoidHom.mem_ker]
      exact ⟨fun e => ⟨⟨q, (hφ q).symm.trans e⟩, rfl⟩, fun ⟨o, e⟩ => e ▸ (hφ o).trans o.2⟩
    have hc : Nat.card φ.ker = p ^ (2 * h l) := by
      rw [hr, ← Subgroup.index_ker]
      exact fix_card x' sf _ fr
    have el : NodalCurveReduction.IsElementaryAbelianQuotient p ⊥ φ.ker := by
      rw [hr]
      rintro _ ⟨a, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [← map_pow]
        refine Subgroup.mem_bot.2 ((fr (a ^ p)).2 fun χ _ => ?_)
        rw [map_pow]
        apply Multiplicative.toAdd.injective
        simp
      · rintro _ ⟨b, rfl⟩
        rw [← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul]
        refine Subgroup.mem_bot.2 ((fr (a * b * a⁻¹ * b⁻¹)).2 fun χ _ => ?_)
        simp
    have hi : (r (l + 1)).ker.index = p ^ (2 * h l) * (r l).ker.index := by
      rw [Subgroup.index_ker, Subgroup.index_ker, MonoidHom.range_eq_top.2 s1, MonoidHom.range_eq_top.2 s0, Subgroup.card_top, ← hc, ← MonoidHom.range_eq_top.2 sφ,
        ← Subgroup.index_ker, Subgroup.card_mul_index]
    have eu' : X.G.eu = p ^ (2 * h l) * ((2 * h l : ℕ) - 2) := by
      rw [eu, e1, hi]
      generalize Y.g - 1 = n at e0
      have : (h l : ℤ) = (r l).ker.index * n + 1 := by exact_mod_cast e0
      push_cast
      rw [this]; ring
    rcases hn _ X _ ω cn cq (h2h _) bs p (2 * h l) _ _ φ A _ _ d1.2.2.2.1 sφ el hc (by exact_mod_cast d0) eu' dg ch ac _ hq with e | ⟨η, δ, hη, e⟩
    · exact .inl (by rw [← hφ q, e, φ.map_one])
    · obtain ⟨i, u, n, rfl⟩ := st δ η hη
      exact .inr ⟨i, u, n, by rw [← hφ q, ← e]; simp only [map_zpow, hφ]⟩
end ProPGrothendieck.NodalFibres
