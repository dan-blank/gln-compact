import Functoriality.SmallRank.PadicGroups.LocalSections.FlatSections
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
namespace LA
section P
variable {A : Type} [CommRing A]
theorem P_mul (a a' : GL (Fin n) A) (b b' : Sym n A) :
    ∃ c, mS a * nS b * (mS a' * nS b') = mS (a * a') * nS c :=
  ⟨symCongruence (a'⁻¹).val b + b', by rw [siegelLevi_mul, siegelUnipotent_add₂, mul_assoc, ← mul_assoc (nS b), siegelUnipotent_mul_siegelLevi]; group⟩
theorem P_inv (a : GL (Fin n) A) (b : Sym n A) : ∃ c, (mS a * nS b)⁻¹ = mS a⁻¹ * nS c :=
  ⟨_, by rw [_root_.mul_inv_rev, ← siegelUnipotent_neg₂, ← siegelLevi_inv, siegelUnipotent_mul_siegelLevi]⟩
end P
theorem tw_c {m : ℕ} (du : Bool) {a : GL (Fin n) (Fv F v)} (h : a ∈ PrincipalCongruenceSubgroupGL v (Fin n) m) :
    tw du a ∈ PrincipalCongruenceSubgroupGL v (Fin n) m := by
  cases du
  · exact h
  · refine ⟨fun i j => ?_, fun i j => ?_⟩
    · simpa [tw, starGL_val, Matrix.one_apply, eq_comm] using h.2 j.rev i.rev
    · have : (tw true a)⁻¹ = starGL a⁻¹ := (starGL_inv a).symm
      rw [this]
      simpa [starGL_val, Matrix.one_apply, eq_comm] using h.1 j.rev i.rev
theorem tw_K (du : Bool) {a : GL (Fin n) (Fv F v)} (h : a ∈ IntegralGLSubgroup v (Fin n)) : tw du a ∈ IntegralGLSubgroup v (Fin n) := by
  rw [← principalCongruenceSubgroupGL_zero] at h ⊢; exact tw_c du h
variable (n v) in
def SymplecticIwasawaDecomposition : Prop := ∀ g : Sp n (Fv F v), ∃ a b, ∃ k ∈ Kv n v, g = mS a * nS b * k
variable (iw : SymplecticIwasawaDecomposition n v) (M : Mp n v ψ) {𝔣 : Fam n v}
theorem functional_rt_twd_uniT_mul {Λ : 𝔣.Lam} (h : 𝔣.Jac ψ Λ) (du) {z ξ} (hξ : ξ ∈ 𝔣.InducedFamilySpace z) {u} (hu : UniT u) (a) :
    Λ z (rt (signedDualTwist du (u * a)) ξ) = (ψ (supA u.val) : ℂ) * Λ z (rt (signedDualTwist du a) ξ) := by
  cases du
  · exact (rightTranslate_mul₂ u a ξ) ▸ (h.1 z).1 u hu _ (𝔣.isRightInvariantSpace_inducedFamilySpace z a _ hξ)
  · have e : signedDualTwist true (u * a) = (dSign n _ * starGL u * (dSign n _)⁻¹) * signedDualTwist true a := by
      simp [signedDualTwist, starGL_mul, mul_assoc]
    have hu' : UniT (dSign n _ * starGL u * (dSign n _)⁻¹) := hu.star.conj_diagonalGL _
    rw [e, rightTranslate_mul₂, (h.1 z).1 _ hu' _ (𝔣.isRightInvariantSpace_inducedFamilySpace z _ _ hξ), superdiagonalSum_signDiagonal_conj, superdiagonalSum_starGL hu, neg_neg]
end LA
end SymplecticTransfer
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
  (M : Mp n v ψ)
namespace LA
def θ (Φ : SchwartzBruhatSpace n v) (x : M.G) : ℂ := starRingEnd ℂ ((M.ω x Φ).1 0)
theorem theta_central_mul (Φ x) : θ M Φ (M.zz * x) = -θ M Φ x := by simp [θ, M.weilRep_central_eq_neg]
theorem θ_P (Φ a b x) : θ M Φ (M.mt a * M.nt b * x) =
    M.γψ a.val.det * ((‖a.val.det‖ : ℝ) : ℂ) ^ (1 / 2 : ℂ) * θ M Φ x := by
  rw [θ, ω_mul, weilRepresentation_levi_unipotent_apply, ← half_cast, Complex.inv_eq_conj (M.γψ_norm _ (det_ne a))]
  simp [θ, -one_div]
theorem θ_one : θ M (oS n v) 1 = 1 := by simp [θ, oS_apply_zero]
section cell
variable {Y : Type} [AddCommGroup Y] [Module ℂ Y] (du : Bool) (s : ℂ) (ξ : GL (Fin n) (Fv F v) → Y)
  (S : Set (Sp n (Fv F v))) (J : Subgroup (GL (Fin n) (Fv F v)))
theorem cpow_det_mul (a a' : GL (Fin n) (Fv F v)) : ((‖(a * a').val.det‖ : ℝ) : ℂ) ^ s =
    ((‖a.val.det‖ : ℝ) : ℂ) ^ s * ((‖a'.val.det‖ : ℝ) : ℂ) ^ s := by
  rw [Units.val_mul, det_mul, norm_mul, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg (norm_nonneg _) (norm_nonneg _)]
end cell
end LA
end SymplecticTransfer
end
end
