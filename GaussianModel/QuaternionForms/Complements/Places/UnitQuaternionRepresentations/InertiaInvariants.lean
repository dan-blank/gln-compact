import GaussianModel.QuaternionForms.Complements.Places.UnitQuaternionRepresentations.Representations

noncomputable section
set_option maxSynthPendingDepth 3
namespace QuaternionForms.Text.Spins
open Complex Spin MeasureTheory Module Factors TensorProduct
variable {G V W : Type} [Group G] [TopologicalSpace G] [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  {π : Representation ℂ G V}

theorem unitary_tprod {ρ : Representation ℂ G W} (u : IsUnitaryRep π) (v : IsUnitaryRep ρ) : IsUnitaryRep (V := V ⊗[ℂ] W) (π.tprod ρ) := by
  refine ⟨fun g => (mapIsometry ⟨π g, u.norm g⟩ ⟨ρ g, v.norm g⟩).norm_map, fun x => ?_⟩
  induction x with
  | tmul x y => exact (mkL ℂ V W).continuous₂.comp₂ (u.continuous x) (v.continuous y)
  | add x y a b => simpa only [map_add] using a.fun_add b

variable [FiniteDimensional ℂ V]

def withSpin (π : Representation ℂ G V) (u : G →* S3) (n : ℕ) : Representation ℂ G (V ⊗[ℂ] Tensors n) := π.tprod ((spin n).comp u)

omit [TopologicalSpace G] in
theorem trace_withSpin (u n g) : (withSpin π u n g).trace ℂ _ = (π g).trace ℂ V * spinChar n (u g) :=
  (LinearMap.trace_tensorProduct' ..).trans (congrArg _ (trace_spin n _))

variable [MeasurableSpace G] [Scaled G]

theorem exists_eq_exp_mul_pos (ψ : G →* Circle) (c : Continuous ψ) (t : ∀ σ, pos σ = 0 → ψ σ = 1) : ∃ β, ∀ σ, ψ σ = .exp (β * pos σ) := by
  have same {σ τ : G} (e : pos σ = pos τ) : ψ σ = ψ τ := div_eq_one.1 ((map_div ..).symm.trans (t _ (by simp [e])))
  obtain l | ⟨ℓ, h⟩ := Scaled.line_or_cyclic G
  · have e (σ) : ψ (Function.surjInv l (pos σ)) = ψ σ := same (Function.surjInv_eq l _)
    obtain ⟨β, f⟩ := real_char (ψ <| Function.surjInv l ·) ((isProperMap_pos.isClosedMap.isQuotientMap continuous_pos l).continuous_iff.2 (c.congr fun σ => (e σ).symm))
      (l.forall₂.2 fun σ τ => by simp only [← pos_mul, e, map_mul])
    exact ⟨β, fun σ => (e σ).symm.trans (f _)⟩
  obtain ⟨θ, e⟩ := h.exists_frobenius
  refine ⟨(ψ θ).1.arg / ℓ, fun σ => ?_⟩
  obtain ⟨k, f : _ * _ = _⟩ := h.range_eq.le ⟨σ, rfl⟩
  rw [same (τ := θ ^ k) (σ := σ) (by simp [e, f]), ← f, mul_left_comm, div_mul_cancel₀ _ h.pos.ne', Circle.exp_intCast_mul, Circle.exp_arg, map_zpow]

theorem exists_waves (u : IsUnitaryRep π) (t : ∀ σ, pos σ = 0 → ∀ x, π σ x = x) :
    ∃ (b : Basis (Fin (finrank ℂ V)) ℂ V) (β : Fin (finrank ℂ V) → ℝ), ∀ i σ, π σ (b i) = exp (β i * pos σ * I) • b i := by
  let S := {x : V | ∃ β : ℝ, ∀ σ, π σ x = exp (β * pos σ * I) • x}
  suffices h : ⊤ ≤ Submodule.span ℂ S by
    let b := (Basis.ofSpan h).reindex ((Basis.ofSpan h).indexEquiv (finBasis ℂ V))
    choose β e using fun i => show b i ∈ S from Basis.ofSpan_subset h (by simp [b])
    exact ⟨b, β, e⟩
  refine (Submodule.orthogonal_eq_bot_iff.1 (by_contra fun n => ?_)).ge
  let _ : CommGroup (G ⧸ inertia G) := { mul_comm := QuotientGroup.mk_surjective.forall₂.2 fun σ τ => QuotientGroup.eq.2 (by simp; ring) }
  have : Representation.IsTrivial (π.comp (inertia G).subtype) := ⟨fun σ => LinearMap.ext (t σ σ.2)⟩
  have st (σ) : Submodule.span ℂ S ≤ (Submodule.span ℂ S).comap (π σ) := Submodule.span_le.2 fun x ⟨β, e⟩ =>
    show π σ x ∈ Submodule.span ℂ S from e σ ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨β, e⟩)
  obtain ⟨ψ, x, c, m, ne, e⟩ := exists_eigen (π := π.ofQuotient (inertia G)) ⟨QuotientGroup.mk_surjective.forall.2 u.norm,
    fun x => (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 (u.continuous x)⟩ (.id _) continuous_id
    (QuotientGroup.mk_surjective.forall.2 fun σ x (m : x ∈ (Submodule.span ℂ S)ᗮ) y k =>
      show inner ℂ y (π σ x) = 0 by rw [← u.inner σ⁻¹, π.inv_self_apply, m _ (st _ k)]) n
  obtain ⟨β, f⟩ := exists_eq_exp_mul_pos (ψ.comp (QuotientGroup.mk' _)) (c.comp continuous_quot_mk) fun σ z => (congrArg ψ ((QuotientGroup.eq_one_iff σ).2 z)).trans ψ.map_one
  exact ne (inner_self_eq_zero.1 (m x (Submodule.subset_span ⟨β, fun σ => (e σ).trans (by rw [show ψ σ = _ from f σ]; simp)⟩)))

end QuaternionForms.Text.Spins
