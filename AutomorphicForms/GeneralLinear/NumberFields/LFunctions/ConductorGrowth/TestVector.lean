import AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ConductorGrowth.Steps

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Growth
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Main.Top
open GeneralLinearForms.ReductionTheory (NK)
open GeneralLinearForms.ConverseTheoremPreliminaries (IsTrivialOffPlaces nm)
open GeneralLinearForms.WhittakerRays (IsUnramifiedCharacterOff InCuspidalClass act Ofs)
open GeneralLinearForms.GodementJacquet (hh)
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {m n : ℕ}

theorem par_eigen {f : Form k} {S : Finset (Pl k)} {α} (h : Par f S α) : Eigen f := S.eventually_cofinite_notMem.mono fun v hv => ⟨_, h v hv⟩

theorem TestVectorModel.univ {S : Set (Pl k)} {N : (Ad k)ˣ} (h : IsModulus₂ S N) : IsModulus₂ Set.univ N := ⟨h.1, h.2.1, fun _ h => (h trivial).elim⟩

theorem TestVectorClass.act {η} {S : Finset (Pl k)} {α} {φ ψ : AdelicBoundedContinuous k n} {ν : G k n →₀ ℂ} (h : In η S α φ) (hν : ∀ y ∈ ν.support, IsTrivialOffPlaces S y) (e : ⇑ψ = act ν φ) : In η S α ψ := by
  obtain ⟨⟨V, -, hV⟩, H⟩ := smooth_vectors_aux_two k n η S ∅ α 1 fun v hv => (h.2.2 v hv).1
  have l : ∀ w : AdelicBoundedContinuous k n, Lev ∅ 1 w := fun w y g hy => by
    rw [(adelicAnalysis_aux_three_holds k n).ext y 1 (Units.ext (by simpa [sub_eq_zero] using hy.1)) fun v => by simp [hy.2.1 v], mul_one]
  have : ψ = ∑ y ∈ ν.support, ν y • RightTranslationOperator₂ y φ := by ext g; simp [e, WhittakerRays.act, Finsupp.sum, RightTranslationOperator₂]
  exact ((hV _).1 (this ▸ V.sum_mem fun y hy => V.smul_mem _ ((hV _).2 ⟨(H φ).1 y (hν y hy).2 h, l _⟩))).1

theorem exists_fin (t : (Ad k)ˣ) : ∃ u : (Ad k)ˣ, pinf u.val = 1 ∧ ∀ v, pv v u.val = pv v t.val :=
  ⟨⟨(1, t.val.2), (1, t.inv.2), Prod.ext (one_mul _) (congrArg Prod.snd t.val_inv :), Prod.ext (one_mul _) (congrArg Prod.snd t.inv_val :)⟩,
    map_one (InfiniteAdeleRing.ringEquiv_mixedSpace k), fun _ => rfl⟩

theorem HasAnalyticLevel.lev {N t u : (Ad k)ˣ} {φ : G k (m + 1) → ℂ} (h : HasAnalyticLevel N t φ) (ht : IsIntegralAdele₂ t.val) (hu : ∀ v, ‖pv v u.val‖ ≤ ‖pv v N.val‖ * ‖pv v t.val‖) : Lev Set.univ u φ :=
  fun y g hy => h y g (Units.ext (by simpa [sub_eq_zero] using hy.1)) fun v => ⟨(hy.2.2 v).1, fun a b => ((hy.2.2 v).2 a b).trans ((hu v).trans (by
    split_ifs; exacts [le_rfl, mul_le_mul_of_nonneg_left (ht v) (norm_nonneg _)]))⟩

theorem HasAnalyticLevel.ex {N t : (Ad k)ˣ} {φ : G k (m + 1) → ℂ} (h : HasAnalyticLevel N t φ) (hN : IsModulus₂ Set.univ N) (ht : IsIntegralAdele₂ t.val) : ∃ M, IsModulus₂ Set.univ M ∧ Lev Set.univ M φ := by
  obtain ⟨u, u1, u2⟩ := exists_fin t
  exact ⟨N * u, ⟨by simp [hN.1, u1], fun v => by simpa [u2] using mul_le_one₀ (hN.2.1 v) (norm_nonneg _) (ht v), fun _ h => (h trivial).elim⟩,
    h.lev ht fun v => by simp [u2]⟩

theorem one_le_analyticConductor (S : Finset (Pl k)) a l y : 1 ≤ analyticConductor S a l y :=
  one_le_mul_of_one_le_of_one_le (Finset.prod_induction _ (1 ≤ ·) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl fun v _ => one_le_pow₀ (le_trans one_le_two ((numberFieldPlaces_residueCard_holds k).1 v)))
    (Multiset.prod_induction (1 ≤ ·) _ (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl fun x hx => by
      obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 hx; simp)

end GeneralLinearForms.Growth
