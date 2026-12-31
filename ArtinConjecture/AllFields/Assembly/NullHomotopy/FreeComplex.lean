import Mathlib
noncomputable section
open TensorProduct IsLocalRing Submodule
namespace ArtinAllFields.Top.HomotopyCayleyHamilton
variable {Λ A B C : Type} [CommRing Λ] [AddCommGroup A] [Module Λ A] [AddCommGroup B] [Module Λ B] [AddCommGroup C] [Module Λ C]

theorem exists_lift [Module.Projective Λ A] (f : A →ₗ[Λ] C) (g : B →ₗ[Λ] C) (h : ∀ x, ∃ y, g y = f x) :
    ∃ l : A →ₗ[Λ] B, ∀ x, g (l x) = f x := by
  obtain ⟨l, hl⟩ := Module.projective_lifting_property g.rangeRestrict (f.codRestrict (LinearMap.range g) h) g.surjective_rangeRestrict
  exact ⟨l, fun x => congr(($hl x).1)⟩

theorem exists_pow_eq_bot (Λ : Type) [CommRing Λ] [IsArtinianRing Λ] [IsLocalRing Λ] : ∃ n : ℕ, maximalIdeal Λ ^ n = ⊥ := by
  have := IsArtinianRing.isNilpotent_jacobson_bot (R := Λ)
  rwa [jacobson_eq_maximalIdeal _ bot_ne_top] at this

theorem nakayama [IsArtinianRing Λ] [IsLocalRing Λ] {Q S : Submodule Λ B} (h : Q ≤ S ⊔ maximalIdeal Λ • Q) : Q ≤ S := by
  have : ∀ n : ℕ, Q ≤ S ⊔ maximalIdeal Λ ^ n • Q := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      refine ih.trans (sup_le le_sup_left ((smul_mono_right _ h).trans ?_))
      rw [Submodule.smul_sup, _root_.pow_succ, Submodule.mul_smul]
      exact sup_le_sup_right smul_le_right _
  obtain ⟨n, hn⟩ := exists_pow_eq_bot Λ
  simpa [hn] using this n

theorem one_tmul_eq_zero (I : Ideal Λ) (x : B) : (1 : Λ ⧸ I) ⊗ₜ[Λ] x = 0 ↔ x ∈ I • (⊤ : Submodule Λ B) := by
  rw [← quotTensorEquivQuotSMul_symm_mk, LinearEquiv.map_eq_zero_iff, Submodule.Quotient.mk_eq_zero]

theorem free_of_flat [IsArtinianRing Λ] [IsLocalRing Λ] [Module.Flat Λ B] : Module.Free Λ B := by
  let w := Module.Free.chooseBasis (ResidueField Λ) (ResidueField Λ ⊗[Λ] B)
  obtain ⟨v, eq⟩ := (TensorProduct.mk_surjective Λ B (ResidueField Λ) Ideal.Quotient.mk_surjective).comp_left w
  beta_reduce at eq
  refine .of_basis (.mk (Module.IsLocalRing.linearIndependent_of_flat v (eq ▸ w.linearIndependent)) (nakayama fun x _ => ?_))
  have : (span Λ (Set.range v)).map (TensorProduct.mk Λ (ResidueField Λ) B 1) = ⊤ := by
    rw [Submodule.map_span, ← Set.range_comp, eq, ← restrictScalars_span Λ (ResidueField Λ) Ideal.Quotient.mk_surjective, w.span_eq]
    rfl
  obtain ⟨y, hy, e⟩ := this.ge (mem_top (x := 1 ⊗ₜ x))
  refine mem_sup.2 ⟨y, hy, x - y, (one_tmul_eq_zero _ _).1 ?_, by abel⟩
  rw [tmul_sub]
  exact sub_eq_zero.2 e.symm

variable (a : A →ₗ[Λ] B) (b : B →ₗ[Λ] C)

variable {a b}

end ArtinAllFields.Top.HomotopyCayleyHamilton
