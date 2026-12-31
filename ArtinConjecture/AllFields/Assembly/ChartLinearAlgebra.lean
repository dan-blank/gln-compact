import ArtinConjecture.AllFields.Assembly.NullHomotopy.Defs
noncomputable section
open CategoryTheory MonoidalCategory TensorProduct IsLocalRing
namespace ArtinAllFields.Top.ChartAux
variable {Λ Γ M N : Type} [CommRing Λ] [Group Γ] [AddCommGroup M] [Module Λ M] [AddCommGroup N] [Module Λ N] {I : Ideal Λ}

theorem map_mem (f : M →ₗ[Λ] N) {x : M} (h : x ∈ I • (⊤ : Submodule Λ M)) : f x ∈ I • (⊤ : Submodule Λ N) :=
  Submodule.smul_top_le_comap_smul_top I f h

theorem map_sub_mem (f : M →ₗ[Λ] N) {x y : M} (h : x - y ∈ I • (⊤ : Submodule Λ M)) : f x - f y ∈ I • (⊤ : Submodule Λ N) :=
  map_sub f x y ▸ map_mem f h

theorem nakayama (hI : IsNilpotent I) (U : Submodule Λ M) (h : ∀ x, ∃ u ∈ U, x - u ∈ I • (⊤ : Submodule Λ M)) : U = ⊤ := by
  have h1 : U ⊔ I • ⊤ = ⊤ := eq_top_iff.2 fun x _ => by
    obtain ⟨u, hu, hx⟩ := h x
    exact Submodule.mem_sup.2 ⟨u, hu, _, hx, by abel⟩
  have h2 : ∀ n : ℕ, ⊤ ≤ U ⊔ I ^ n • ⊤ := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      refine ih.trans (sup_le le_sup_left ?_)
      conv_lhs => rw [← h1]
      rw [Submodule.smul_sup, pow_succ, Submodule.mul_smul]
      exact sup_le_sup_right Submodule.smul_le_right _
  obtain ⟨n, hn⟩ := hI
  simpa [hn] using h2 n

theorem isUnit_of_sub (hI : IsNilpotent I) (u : Module.End Λ M) (h : ∀ x, u x - x ∈ I • (⊤ : Submodule Λ M)) : IsUnit u := by
  have h2 : ∀ (n : ℕ) x, ((u - 1) ^ n) x ∈ I ^ n • (⊤ : Submodule Λ M) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      intro x
      rw [pow_succ' (u - 1), Module.End.mul_apply, pow_succ I, Submodule.mul_smul]
      refine Submodule.smul_induction_on (p := fun y => (u - 1) y ∈ I ^ n • I • (⊤ : Submodule Λ M)) (ih x)
        (fun a ha y _ => ?_) fun y z hy hz => ?_
      · rw [map_smul]; exact Submodule.smul_mem_smul ha (h y)
      · rw [map_add]; exact add_mem hy hz
  obtain ⟨n, hn⟩ := hI
  have : IsNilpotent (u - 1) := ⟨n, LinearMap.ext fun x => by simpa [hn] using h2 n x⟩
  simpa using this.isUnit_add_one

theorem one_tmul_eq_zero [IsLocalRing Λ] (x : M) :
    (1 : ResidueField Λ) ⊗ₜ[Λ] x = 0 ↔ x ∈ maximalIdeal Λ • (⊤ : Submodule Λ M) := by
  change (1 : Λ ⧸ maximalIdeal Λ) ⊗ₜ[Λ] x = 0 ↔ _
  rw [← (quotTensorEquivQuotSMul M (maximalIdeal Λ)).map_eq_zero_iff, quotTensorEquivQuotSMul_mk_one_tmul,
    Submodule.Quotient.mk_eq_zero]

end ArtinAllFields.Top.ChartAux
