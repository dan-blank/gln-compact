import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.FrobeniusSteps

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open Module
open ProPGrothendieck.MeasureValuedCocycles (Pf)
section
variable {C Γ V H : Type} [Field C] [Group Γ] [AddCommGroup V] [Module C V] [FiniteDimensional C V] [AddCommGroup H] [Module C H] (ρ : Γ →* End C V) (η : Γ →* End C H)
theorem exists_intertwiners_sum_comp_eq (ss : ∀ W : Submodule C V, (∀ e, W.map (ρ e) ≤ W) → ∃ W', (∀ e, W'.map (ρ e) ≤ W') ∧ IsCompl W W') (ir : Algebra.adjoin C (Set.range η) = ⊤) {S : V →ₗ[C] H} (s0 : S ≠ 0)
    (hS : ∀ e, S ∘ₗ ρ e = η e ∘ₗ S) : (∀ x, (∀ e, Commute x (ρ e)) → ∃ b, (∀ e, Commute b (ρ e)) ∧ x * b * x = x) ∧
    (∀ y, (∀ x, (∀ e, Commute x (ρ e)) → Commute y x) → y ∈ Submodule.span C (Set.range ρ)) ∧ FiniteDimensional C H ∧ (∃ T : H →ₗ[C] V, T ≠ 0 ∧ ∀ e, T ∘ₗ η e = ρ e ∘ₗ T) ∧
    ∃ (n : ℕ) (T : Fin n → H →ₗ[C] V) (Q : Fin n → V →ₗ[C] H), (∀ i, Q i ∘ₗ T i = 1 ∧ ∀ e, T i ∘ₗ η e = ρ e ∘ₗ T i ∧ Q i ∘ₗ ρ e = η e ∘ₗ Q i) ∧
      ∀ U : H →ₗ[C] V, (∀ e, U ∘ₗ η e = ρ e ∘ₗ U) → (∑ i, T i ∘ₗ Q i) ∘ₗ U = U := by
  classical
  let a := MonoidAlgebra.lift C (End C V) Γ ρ
  let b := MonoidAlgebra.lift C (End C H) Γ η
  let _ : Module (MonoidAlgebra C Γ) V := Module.compHom V a.toRingHom
  let _ : Module (MonoidAlgebra C Γ) H := Module.compHom H b.toRingHom
  have : IsScalarTower C (MonoidAlgebra C Γ) V := ⟨fun c r v => DFunLike.congr_fun (map_smul a c r) v⟩
  have : IsScalarTower C (MonoidAlgebra C Γ) H := ⟨fun c r v => DFunLike.congr_fun (map_smul b c r) v⟩
  have ga : ∀ e (v : V), MonoidAlgebra.of C Γ e • v = ρ e v := fun e v => DFunLike.congr_fun (MonoidAlgebra.lift_of ρ e) v
  have gb : ∀ e (v : H), MonoidAlgebra.of C Γ e • v = η e v := fun e v => DFunLike.congr_fun (MonoidAlgebra.lift_of η e) v
  have up : ∀ {M N : Type} [AddCommGroup M] [Module C M] [Module (MonoidAlgebra C Γ) M] [IsScalarTower C (MonoidAlgebra C Γ) M] [AddCommGroup N] [Module C N] [Module (MonoidAlgebra C Γ) N] [IsScalarTower C (MonoidAlgebra C Γ) N]
      (f : M →ₗ[C] N), (∀ e v, f (MonoidAlgebra.of C Γ e • v) = MonoidAlgebra.of C Γ e • f v) → ∃ g : M →ₗ[MonoidAlgebra C Γ] N, g.restrictScalars C = f := fun f h =>
    ⟨⟨f.toAddHom, fun r v => by
      show f (r • v) = r • f v
      induction r using MonoidAlgebra.induction_on with
      | of e => exact h e v
      | add r s i j => rw [add_smul, add_smul, map_add, i, j]
      | smul c r i => rw [smul_assoc, smul_assoc, map_smul, i]⟩, rfl⟩
  have : IsSemisimpleModule (MonoidAlgebra C Γ) V := (isSemisimpleModule_iff _ _).2 ⟨fun W => by
    obtain ⟨W', h, c⟩ := ss (W.restrictScalars C) (by rintro e _ ⟨v, m, rfl⟩; exact ga e v ▸ W.smul_mem _ m)
    exact ⟨⟨W'.toAddSubmonoid, fun r v m => by
      show r • v ∈ W'
      induction r using MonoidAlgebra.induction_on with
      | of e => exact ga e v ▸ h e ⟨v, m, rfl⟩
      | add r s i j => exact add_smul r s v ▸ add_mem i j
      | smul c r i => exact smul_assoc c r v ▸ W'.smul_mem c i⟩, (Submodule.isCompl_restrictScalars_iff C).1 c⟩⟩
  obtain ⟨S, rfl⟩ := up S fun e v => by rw [ga, gb]; exact DFunLike.congr_fun (hS e) v
  have : Nontrivial H := not_subsingleton_iff_nontrivial.1 fun _ => s0 (Subsingleton.elim _ _)
  have : IsSimpleModule (MonoidAlgebra C Γ) H := isSimpleModule_iff_toSpanSingleton_surjective.2 ⟨this, fun v n w => by
    obtain ⟨f, h⟩ := IsSimpleModule.toSpanSingleton_surjective (End C H) n w
    obtain ⟨r, rfl⟩ : f ∈ b.range := (ir.ge.trans (Algebra.adjoin_le (S := b.range) (Set.range_subset_iff.2 fun e => ⟨_, MonoidAlgebra.lift_of η e⟩))) trivial
    exact ⟨r, h⟩⟩
  have su := LinearMap.surjective_of_ne_zero (f := S) (by rintro rfl; exact s0 rfl)
  have cm : ∀ x : End (MonoidAlgebra C Γ) V, ∀ e, Commute (x.restrictScalars C) (ρ e) := fun x e => LinearMap.ext fun v => by simp [← ga]
  refine ⟨fun x h => ?_, fun y h => ?_, .of_surjective (S.restrictScalars C) su, ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := up x fun e v => by rw [ga, ga]; exact DFunLike.congr_fun (h e) v
    obtain ⟨π, u⟩ := IsSemisimpleModule.extension_property _ x.range.subtype_injective .id
    obtain ⟨c, w⟩ := IsSemisimpleModule.lifting_property _ x.surjective_rangeRestrict π
    exact ⟨_, cm c, LinearMap.ext fun v => show x (c (x v)) = x v from (congrArg Subtype.val (DFunLike.congr_fun w (x v))).trans (congrArg Subtype.val (DFunLike.congr_fun u ⟨_, v, rfl⟩))⟩
  · obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := C) (M := V)
    obtain ⟨r, u⟩ := jacobson_density (R := MonoidAlgebra C Γ) ⟨y.toAddHom, fun x v => DFunLike.congr_fun (h _ (cm x)) v⟩ s
    rw [show y = a r from LinearMap.ext_on hs u]
    clear u
    induction r using MonoidAlgebra.induction_on with
    | of e => exact Submodule.subset_span ⟨e, (MonoidAlgebra.lift_of ρ e).symm⟩
    | add r s i j => exact map_add a r s ▸ add_mem i j
    | smul c r i => exact map_smul a c r ▸ Submodule.smul_mem _ c i
  · obtain ⟨T, u⟩ := IsSemisimpleModule.lifting_property S su .id
    obtain ⟨v, n⟩ := exists_ne (0 : H)
    exact ⟨T.restrictScalars C, fun z => n (by rw [← show S (T v) = v from DFunLike.congr_fun u v, show T v = 0 from DFunLike.congr_fun z v, map_zero]), fun e => LinearMap.ext fun v => by simp [← ga, ← gb]⟩
  have : Module.Finite (MonoidAlgebra C Γ) V := .of_restrictScalars_finite C _ _
  obtain ⟨π, u⟩ := IsSemisimpleModule.extension_property _ (isotypicComponent (MonoidAlgebra C Γ) V H).subtype_injective .id
  replace u : ∀ v : isotypicComponent (MonoidAlgebra C Γ) V H, π v = v := DFunLike.congr_fun u
  have : Module.Finite (MonoidAlgebra C Γ) (isotypicComponent (MonoidAlgebra C Γ) V H) := .of_surjective π fun v => ⟨v, u v⟩
  obtain ⟨n, ⟨φ⟩⟩ := (IsIsotypicOfType.isotypicComponent (MonoidAlgebra C Γ) V H).linearEquiv_fun
  refine ⟨n, fun i => (Submodule.subtype _ ∘ₗ φ.symm.toLinearMap ∘ₗ LinearMap.single _ (fun _ => H) i).restrictScalars C, fun i => (LinearMap.proj i ∘ₗ φ.toLinearMap ∘ₗ π).restrictScalars C,
    fun i => ⟨LinearMap.ext fun v => by simp [u], fun e => ⟨LinearMap.ext fun v => ?_, LinearMap.ext fun v => ?_⟩⟩, fun U h => LinearMap.ext fun v => ?_⟩
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, ← ga, ← gb, LinearMap.restrictScalars_apply, map_smul]; rfl
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, ← ga, ← gb, LinearMap.restrictScalars_apply, map_smul]; rfl
  obtain ⟨U, rfl⟩ := up U fun e v => by rw [ga, gb]; exact DFunLike.congr_fun (h e) v
  have m : U v ∈ isotypicComponent (MonoidAlgebra C Γ) V H := U.le_comap_isotypicComponent H (Submodule.mem_sSup_of_mem (S := {m | Nonempty (m ≃ₗ[MonoidAlgebra C Γ] H)}) (s := ⊤) (Nonempty.intro Submodule.topEquiv) trivial)
  have := congrArg (fun z => (φ.symm z).1) (Finset.univ_sum_single (φ ⟨_, m⟩))
  simpa [u ⟨_, m⟩] using this
end
theorem eventually_trace_mem_of_mem_span {C Γ V : Type} [Field C] [AddCommGroup V] [Module C V] (ρ : Γ → End C V) (Z : Subfield C) (𝓕 : Filter Γ) {S : Set (End C V)} (h : ∀ B ∈ S, ∀ᶠ e in 𝓕, ∃ t : ℚ, (ρ e * B).trace C V = t)
    {B} (m : B ∈ Submodule.span Z S) : ∀ᶠ e in 𝓕, (ρ e * B).trace C V ∈ Z := by
  induction m using Submodule.span_induction with
  | mem B m => exact (h B m).mono fun e ⟨t, y⟩ => y ▸ SubfieldClass.ratCast_mem _ t
  | zero => exact .of_forall fun e => by rw [mul_zero, map_zero]; exact zero_mem _
  | add _ _ _ _ i j => exact (i.and j).mono fun e x => by rw [mul_add, map_add]; exact add_mem x.1 x.2
  | smul t _ _ i => exact i.mono fun e x => by rw [Subfield.smul_def, mul_smul_comm, map_smul]; exact mul_mem t.2 x
end ProPGrothendieck.AbsoluteGenusZero
