import AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.CuspidalInertia.ConjugationOnKernel

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative NumberField ProPGrothendieck.MeasureValuedCocycles
section
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {B F E B' P E' P' E'' : Type} [Group B] [TopologicalSpace B] [Group F] [TopologicalSpace F]
  [Group E] [TopologicalSpace E] [Group B'] [TopologicalSpace B'] [Group P] [TopologicalSpace P] [Group E'] [TopologicalSpace E']
  [Group P'] [TopologicalSpace P'] [Group E''] [TopologicalSpace E''] {χ : B →* ℤ_[p]ˣ}
  {M : Mx χ g n F E} {r : B' →* E} (A : AddedCusp M r P E') (A' : AddedCusp M r P' E'')
def FilledGroupOfAddedCusp (h : 2 < 2 * g + n) : FilledCuspSurfaceGroup p g n P F := ⟨A.N.S, A.φ, h, A.onto, A.ker⟩
theorem Bl_congr_kernelConj (hCU : HyperbolicSurfaceCuspLemma) [Pf P] [Pf E'] [Pf P'] (h : 2 < 2 * g + n) (α : P ≃* P') (hN : IsNormalisedCuspidalIso A A' α) (e : E') (he : e ∈ LastCuspNormalisingLifts A) :
    (FilledGroupOfAddedCusp A' h).IsLastCuspAutomorphism (MulAut.congr α (KernelConj A.N e), KernelConj M (r (A.N.π e)), χ (M.π (r (A.N.π e)))) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hN
  refine ⟨?_, fun q => ?_, fun t => ?_, ?_⟩
  · exact h1.comp ((continuous_kernelConj_apply A.N continuous_const continuous_id).comp h2)
  · obtain ⟨y, rfl⟩ := α.surjective q
    change A'.φ (α (KernelConj A.N e (α.symm (α y)))) = KernelConj M _ (A'.φ (α y))
    rw [α.symm_apply_apply, h3, h3, phi_kernelConj_eq_kernelConj_phi, he.1]
  · change α (KernelConj A.N e (α.symm (A'.N.S.c (Fin.last n) (ofAdd t)))) = A'.N.S.c (Fin.last n) (ofAdd _)
    rw [← h5, α.symm_apply_apply, he.2, h5]
  · refine exists_perm_isConj_cusp_generators hCU A'.N.S (by omega) _ _ fun i => ?_
    obtain ⟨i', hi⟩ := (A.N.mark e _ (j_kernelConj A.N e)).1 i
    refine ⟨i', (h4 i' _).trans ((α.toMonoidHom.map_isConj hi).trans ?_)⟩
    have := (MulAut.congr α (KernelConj A.N e)).toMonoidHom.map_isConj (h4 i 1).symm
    simpa using this
theorem filledGroup_N_refl : IsNormalisedCuspidalIso A A (MulEquiv.refl P) :=
  ⟨continuous_id, continuous_id, fun _ => rfl, fun _ _ => IsConj.refl _, fun _ => rfl⟩
def LiftPairsOverPoint : Subgroup (E' × E'') := (LastCuspNormalisingLifts A).prod (LastCuspNormalisingLifts A') ⊓
  (A.N.π.toMonoidHom.comp (MonoidHom.fst _ _)).eqLocus (A'.N.π.toMonoidHom.comp (MonoidHom.snd _ _))
def LiftPairsProjection : LiftPairsOverPoint A A' →ₜ* B' where
  toMonoidHom := A.N.π.toMonoidHom.comp ((MonoidHom.fst _ _).comp (LiftPairsOverPoint A A').subtype)
  continuous_toFun := A.N.π.continuous.comp (continuous_fst.comp continuous_subtype_val)
theorem filledGroup_pr_surjective [Pf P] [Pf E'] [Pf P'] [Pf E''] : Function.Surjective (LiftPairsProjection A A') := by
  intro x
  obtain ⟨e, h1, h2⟩ := exists_mem_subgroupD_proj_eq A x
  obtain ⟨e', h3, h4⟩ := exists_mem_subgroupD_proj_eq A' x
  exact ⟨⟨(e, e'), ⟨h1, h3⟩, h2.trans h4.symm⟩, h2⟩
theorem filledGroup_E_top_of_conj_lastCusp [Pf F] [Pf P] [Pf E'] [Pf P'] [Pf E''] (α : P ≃* P') (hN : IsNormalisedCuspidalIso A A' α)
    (h : ∀ x : LiftPairsOverPoint A A', ∃ t, KernelConj A'.N x.1.2 * (MulAut.congr α (KernelConj A.N x.1.1))⁻¹ = MulAut.conj (A'.N.S.c (Fin.last n) (ofAdd t))) :
    IntertwinesKernelConj A A' ⊤ α := by
  intro d _
  obtain ⟨x, hx⟩ := filledGroup_pr_surjective A A' (A.N.π d)
  obtain ⟨t, ht⟩ := h x
  obtain ⟨⟨e, e'⟩, ⟨h1, h2⟩, h3⟩ := x
  change A.N.π e = A.N.π d at hx
  change A.N.π e = A'.N.π e' at h3
  obtain ⟨q, hq⟩ := (A.N.ex (d * e⁻¹)).1 (by simp [hx])
  obtain rfl : d = A.N.j q * e := by rw [hq]; group
  have h4 : A.f e = r (A.N.π e) := h1.1
  have h5 : A'.f e' = r (A'.N.π e') := h2.1
  refine ⟨A'.N.j (α q * (A'.N.S.c (Fin.last n) (ofAdd t))⁻¹) * e', by simp [Mx_proj_comp_j, h3], ?_, fun s => ?_⟩
  · rw [map_mul A'.f, map_mul A.f, A'.fj, A.fj, map_mul A'.φ, map_inv A'.φ, phi_last_cusp_generator_eq_one, hN.2.2.1, h4, h5, h3]; simp
  · have ht' : KernelConj A'.N e' = _ := mul_inv_eq_iff_eq_mul.1 ht
    rw [map_mul (KernelConj A'.N), map_mul (KernelConj A.N), kernelConj_j_eq_conj, kernelConj_j_eq_conj, ht']
    simp [mul_assoc]
end
end ProPGrothendieck.CuspidalExtension
