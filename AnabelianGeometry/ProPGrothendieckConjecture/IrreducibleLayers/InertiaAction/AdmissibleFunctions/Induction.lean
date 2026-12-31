import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Statements.AdmissibleFunctions

noncomputable section
namespace ProPGrothendieck.IR.J2
open Filter Topology Matrix Module
open ProPGrothendieck.MeasureValuedCocycles (Pf)
open scoped Kronecker
variable {p : ℕ} [Fact p.Prime] {Γ : Type} [Group Γ] [TopologicalSpace Γ] [Pf Γ]
theorem exists_openNormalSubgroup_subset_of_mem_nhds_one {s : Set Γ} (h : s ∈ 𝓝 1) : ∃ V : OpenNormalSubgroup Γ, (V : Set Γ) ⊆ s :=
  let ⟨_, a, b, c⟩ := mem_nhds_iff.1 h
  (ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one b c).imp fun _ o => o.trans a
theorem k1_ind {W : Type} [Zero W] [TopologicalSpace W] (U : OpenSubgroup Γ) {f : Γ → W} (h : ContinuousOn f U) : Continuous ((U : Set Γ).indicator f) := continuous_iff_continuousAt.2 fun x => by
  by_cases o : x ∈ (U : Set Γ)
  · exact (h.continuousAt (U.isOpen.mem_nhds o)).congr (eventually_of_mem (U.isOpen.mem_nhds o) fun y m => (Set.indicator_of_mem m _).symm)
  · exact continuousAt_const.congr (eventually_of_mem (U.isClosed.isOpen_compl.mem_nhds o) fun y m => (Set.indicator_of_notMem m _).symm)
theorem k1_rep {W : Type} [AddCommGroup W] [Module ℚ_[p] W] [TopologicalSpace W] [IsTopologicalAddGroup W] [ContinuousSMul ℚ_[p] W] [T2Space W] (S : Submodule ℚ_[p] (Γ → W)) [FiniteDimensional ℚ_[p] S]
    (c : ∀ F ∈ S, Continuous F) (t : ∀ x, ∀ F ∈ S, (F <| · * x) ∈ S) : ∃ (n : ℕ) (b : Basis (Fin n) ℚ_[p] S) (τ : Γ →* End ℚ_[p] S) (r : Γ →* Matrix (Fin n) (Fin n) ℚ_[p]), Continuous r ∧
      ∀ x, r x = LinearMap.toMatrix b b (τ x) ∧ ∀ F y, (τ x F).1 y = F.1 (y * x) := by
  let b := finBasis ℚ_[p] S
  let τ : Γ →* End ℚ_[p] S := ⟨⟨fun x => (LinearMap.funLeft _ _ (· * x)).restrict (t x), by ext; simp⟩, fun x y => by ext F z; exact congrArg F.1 (mul_assoc ..).symm⟩
  refine ⟨_, b, τ, (LinearMap.toMatrixAlgEquiv b : _ →* _).comp τ, continuous_matrix fun i k => ?_, fun x => ⟨rfl, fun _ _ => rfl⟩⟩
  have := (b.coord i).continuous_of_finiteDimensional.comp (f := fun x => τ x (b k)) ((continuous_pi fun y => (c _ (b k).2).comp (continuous_const_mul y)).subtype_mk _)
  exact this.congr fun x => (LinearMap.toMatrixAlgEquiv_apply b _ _ _).symm
theorem k1_fd {V : OpenSubgroup Γ} {S : Submodule ℚ_[p] (Γ → ℂ_[p])} [FiniteDimensional ℚ_[p] S] {f F : Γ → ℂ_[p]} (b : ∀ u ∈ V, ∃ h ∈ S, ∀ y ∈ V, f (y * u) = h y) (F1 : ∀ y ∈ V, F y = f y) (F0 : ∀ y ∉ V, F y = 0) :
    FiniteDimensional ℚ_[p] (Submodule.span ℚ_[p] (Set.range fun g y => F (y * g))) := by
  classical
  let I : Γ → End ℚ_[p] (Γ → ℂ_[p]) := fun t => .pi fun y => if y * t ∈ V then .proj (y * t) else 0
  refine Submodule.finiteDimensional_of_le (S₂ := ⨆ c : Γ ⧸ V.toSubgroup, S.map (I c.out)) (Submodule.span_le.2 ?_)
  rintro _ ⟨g, rfl⟩
  obtain ⟨u, e⟩ := QuotientGroup.mk_out_eq_mul V.toSubgroup g
  obtain ⟨h, c, d⟩ := b _ (inv_mem u.2)
  refine Submodule.mem_iSup_of_mem (g : Γ ⧸ V.toSubgroup) ⟨h, c, funext fun y => ?_⟩
  simp only [e, I, LinearMap.pi_apply, ← mul_assoc]
  split_ifs with o
  · rw [F1 _ ((mul_mem_cancel_right u.2).1 o), LinearMap.proj_apply, ← d _ o, mul_inv_cancel_right]
  · exact (F0 _ (mt (mul_mem · u.2) o)).symm
end ProPGrothendieck.IR.J2
