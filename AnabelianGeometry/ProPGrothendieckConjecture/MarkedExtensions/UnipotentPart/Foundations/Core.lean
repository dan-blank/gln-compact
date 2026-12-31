import AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPartStatements

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.B
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension Filter Module Submodule
theorem span_range_representations_eq_top {K M D : Type} [Field K] [Monoid M] [Finite D] {V : D → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] [∀ i, Module.Finite K (V i)]
    (ρ : ∀ i, M →* End K (V i)) (h1 : ∀ i, HasNoProperStableSubspace (ρ i) ∧ ∀ s, (∀ u, Commute s (ρ i u)) → ∃ c : K, s = c • 1)
    (h2 : ∀ i k, i ≠ k → ∀ s : V i →ₗ[K] V k, (∀ u, s ∘ₗ ρ i u = ρ k u ∘ₗ s) → s = 0) : span K (Set.range fun u i => ρ i u) = ⊤ := by
  classical
  have := Fintype.ofFinite D
  let R := MonoidAlgebra K M
  let _ (i : D) : Module R (V i) := Module.compHom _ (MonoidAlgebra.lift K _ M (ρ i)).toRingHom
  have sm : ∀ i (r : R) (v : V i), r • v = MonoidAlgebra.lift K _ M (ρ i) r v := fun _ _ _ => rfl
  have (i : D) : IsScalarTower K R (V i) := ⟨fun c r v => by simp [sm]⟩
  have of : ∀ i u (v : V i), ρ i u v = MonoidAlgebra.of K M u • v := fun i u v => by simp [sm]
  have (i : D) : IsSemisimpleModule R (V i) := (isSemisimpleModule_iff _ _).2 ⟨fun A => ((h1 i).1 (A.restrictScalars K) fun u v h => of i u v ▸ A.smul_mem _ h).elim
    (fun e => ⟨⊤, (restrictScalars_eq_bot_iff K R _).1 e ▸ isCompl_bot_top⟩) fun e => ⟨⊥, (restrictScalars_eq_top_iff K R _).1 e ▸ isCompl_top_bot⟩⟩
  refine eq_top_iff.2 fun f _ => ?_
  obtain ⟨T, hT⟩ := Module.finite_def.1 (inferInstance : Module.Finite K (∀ i, V i))
  obtain ⟨r, hr⟩ := jacobson_density (R := R) (M := ∀ i, V i) ⟨(LinearMap.piMap f).toAddHom, fun s v => by
    let c (i k : D) : V i →ₗ[K] V k := (LinearMap.proj k ∘ₗ s ∘ₗ LinearMap.single R V i).restrictScalars K
    have e : ∀ i k u, c i k ∘ₗ ρ i u = ρ k u ∘ₗ c i k := fun i k u => LinearMap.ext fun v => by simp only [c, LinearMap.comp_apply, LinearMap.restrictScalars_apply, of, map_smul]
    have d : ∀ v k, s v k = c k k (v k) := fun v k => by
      conv_lhs => rw [← Finset.univ_sum_single v, map_sum, Finset.sum_apply]
      exact Fintype.sum_eq_single k fun i h => LinearMap.congr_fun (h2 i k h _ (e i k)) _
    funext k
    obtain ⟨a, h⟩ := (h1 k).2 _ (e k k)
    simp [d, h]⟩ T
  have : LinearMap.piMap f = LinearMap.piMap fun i => MonoidAlgebra.lift K _ M (ρ i) r := LinearMap.ext_on hT hr
  rw [show f = fun i => MonoidAlgebra.lift K _ M (ρ i) r from funext fun i => LinearMap.ext fun v => by simpa using congrFun (LinearMap.congr_fun this (Pi.single i v)) i]
  clear hr this
  induction r using MonoidAlgebra.induction_on with
  | of u => exact subset_span ⟨u, by simp⟩
  | add a b u v => simp only [map_add]; exact add_mem u v
  | smul c a u => simp only [map_smul]; exact smul_mem _ c u
theorem foundations_core_statement_holds : BU := by
  intro K M D _ _ _ V _ _ _ ρ
  have k : ∀ i, span K (Set.range (ρ i)) = ⊤ → HasNoProperStableSubspace (ρ i) ∧ ∀ s, (∀ u, Commute s (ρ i u)) → ∃ c : K, s = c • 1 := fun i h => ⟨fun A a => or_iff_not_imp_left.2 fun n => eq_top_iff.2 fun w _ => by
      obtain ⟨v, m, z⟩ := exists_mem_ne_zero_of_ne_bot n
      have := nontrivial_of_ne _ _ z
      obtain ⟨f, rfl⟩ := IsSimpleModule.toSpanSingleton_surjective (End K (V i)) (M := V i) (hm := z) w
      exact span_induction (p := fun f _ => f v ∈ A) (by rintro _ ⟨u, rfl⟩; exact a u v m) (zero_mem _) (fun _ _ _ _ => add_mem) (fun c _ _ => smul_mem _ c) (h.ge (mem_top (x := f))),
    fun s a => ((Algebra.IsCentral.mem_center_iff K).1 (Subalgebra.mem_center_iff.2 fun f => span_induction (p := fun f _ => f * s = s * f) (by rintro _ ⟨u, rfl⟩; exact (a u).symm)
      (by simp) (fun _ _ _ _ u v => by rw [add_mul, mul_add, u, v]) (fun c _ _ u => by simp [u]) (h.ge (mem_top (x := f))))).imp fun c e => e.trans (Algebra.algebraMap_eq_smul_one c)⟩
  refine ⟨fun i => ⟨k i, fun h => ?_⟩, fun h => span_range_representations_eq_top ρ fun i => k i (h i)⟩
  have := congrArg (Submodule.map (LinearMap.proj (R := K) ())) (span_range_representations_eq_top (D := Unit) (fun _ => ρ i) (fun _ => h) fun _ _ n => (n rfl).elim)
  rwa [map_span, ← Set.range_comp, Submodule.map_top, LinearMap.range_eq_top.2 (LinearMap.proj_surjective _)] at this
end ProPGrothendieck.MarkedExtensions₂.B
