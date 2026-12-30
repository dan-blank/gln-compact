import ZilberPink.Shimura.SiegelSpace.UnimodularLatticeEmbedding
import ZilberPink.Siegel.GaloisAction.TransformationLaw
import ZilberPink.Siegel.AuxiliaryStatements
import ZilberPink.MumfordTateComplexity.PeriodTheorem.Nondegeneracy

set_option autoImplicit false
noncomputable section
namespace ShimuraZilberPink.PS
open Matrix Complex SiegelZilberPink SiegelZilberPink.ThetaGaloisAction IntermediateField
open SiegelZilberPink.MumfordTateComplexityBound (Fld ThetaPointInField T4 lev_and isPrimitiveRoot_ex_eight_mul_sq)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem cong_iff {N : ℕ} {A B : Mat g ℤ} : Cong N A B ↔ ∃ K, A = B + N • K := by
  refine ⟨fun h => ?_, fun ⟨K, h⟩ i j => ⟨K i j, by rw [h, add_sub_cancel_left, Matrix.smul_apply, nsmul_eq_mul]⟩⟩
  choose K hK using h
  refine ⟨Matrix.of K, eq_add_of_sub_eq' ?_⟩
  ext i j; rw [hK, Matrix.smul_apply, nsmul_eq_mul, of_apply]
theorem cong_q {N : ℕ} {A B : Mat g ℤ} (h : Cong N A B) : ∃ K, IsIntegralRatMatrix K ∧ toQ A = toQ B + (N : ℚ) • K := by
  obtain ⟨K, rfl⟩ := cong_iff.1 h
  exact ⟨zm K, isIntegralMatrix_intCast K, by rw [← intMatrixCast_nsmul]; exact intMatrixCast_add _ _⟩
def Self (σ : ℂ ≃+* ℂ) (τ : Pt g) : Prop := ∃ (τ' : Pt g) (u : _) (γ : Sp g), Mark σ τ τ' u ∧ act γ.1 τ' = τ

theorem iso (l1 : L1) (l2 : L2) (a1 : GaloisMarkingExists) {σ : ℂ ≃+* ℂ} {τ : Pt g} {u : ℕ → Mat g ℤ} (h : Mark σ τ τ u) {α : Mat g ℚ}
    (hα : α ∈ symplecticGroup (Fin g) ℚ) {N₀ : ℕ} (h0 : 0 < N₀) (hs : ∀ N, 0 < N → N₀ ∣ N → IsIntegralRatMatrix (α * toQ (u N) * α⁻¹)) :
    Self σ (rationalSiegelAction α τ) := by
  obtain ⟨M, hM, a1⟩ := a1 g
  obtain ⟨τ', v, hv, -⟩ := a1 M hM dvd_rfl σ _ (ratAction_mem_siegel_and_intertwines_complexStructure l2 hα h.src).1
  obtain ⟨β, hβ, ⟨D, A, B, hD, hA, hB, hc⟩, rfl⟩ := galoisMarkingSymplecticCompat_holds_of_lemmas l1 l2 g σ τ τ τ' u v α hα h hv
  obtain ⟨w, -, hw⟩ := (mark_iff.1 hv).2.2.inv (datum l1 hv.tgt)
  obtain ⟨δ, hδ, e⟩ : ∃ δ ∈ symplecticGroup (Fin g) ℚ, δ * β = α :=
    ⟨_, (⟨α, hα⟩ * (⟨β, hβ⟩ : symplecticGroup (Fin g) ℚ)⁻¹).2,
      congrArg Subtype.val (inv_mul_cancel_right (⟨α, hα⟩ : symplecticGroup (Fin g) ℚ) ⟨β, hβ⟩)⟩
  have z : IsIntegralRatMatrix δ := by
    obtain ⟨a, a0, za⟩ := exists_isIntegralMatrix_nat_smul δ
    obtain ⟨b, b0, zb⟩ := exists_isIntegralMatrix_nat_smul α⁻¹
    have N0 : 0 < D * (N₀ * (a * b)) := by positivity
    have s := hs _ N0 ((Dvd.intro _ rfl).mul_left D)
    obtain ⟨K, zK, e1⟩ := cong_q (hc _ N0)
    obtain ⟨K', zK', e2⟩ := cong_q (cg_iff.2 (((rho _).map_mul _ _).trans ((hw _ N0).2.trans (rho _).map_one.symm)))
    rw [toQ_mul, show toQ (1 : Mat g ℤ) = 1 from intMatrixCast_one] at e2
    rw [toQ_mul, toQ_mul, hA, hB, Nat.cast_mul, mul_smul, mul_smul_comm, smul_mul_assoc, ← smul_add] at e1
    replace e1 := smul_right_injective _ (by exact_mod_cast hD.ne' : (D : ℚ) ≠ 0) e1
    have zw : IsIntegralRatMatrix (toQ (w (D * (N₀ * (a * b))))) := isIntegralMatrix_intCast _
    generalize toQ (v _) = x, toQ (u _) = y, toQ (w _) = x' at *
    have e3 : δ * x = α * y * α⁻¹ + (N₀ : ℚ) • (((a : ℚ) • δ) * K * ((b : ℚ) • α⁻¹)) := by
      rw [← mul_nonsing_inv_cancel_right α x (SymplecticGroup.symplectic_det hα), e1, ← mul_assoc, mul_add, add_mul,
        ← mul_assoc, e]
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul, Nat.cast_mul, mul_comm (b : ℚ)]
    have e4 : δ = δ * x * x' - ((D * (N₀ * b) : ℕ) : ℚ) • (((a : ℚ) • δ) * K') := by
      rw [mul_assoc, e2, mul_add, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul, ← Nat.cast_mul,
        show D * (N₀ * b) * a = D * (N₀ * (a * b)) by ring, add_sub_cancel_right]
    rw [e4, e3]
    exact ((s.add (((za.mul zK).mul zb).smul _)).mul zw).sub ((za.mul zK').smul _)
  obtain ⟨γ, rfl⟩ := z.ex
  refine ⟨_, v, ⟨γ, SymplecticGroup.mem_iff'.2 (intCastMatrix_inj ?_)⟩, hv, ?_⟩
  · rw [intCastMatrix_mul, intCastMatrix_mul, intCastMatrix_symplecticJ]; exact SymplecticGroup.mem_iff'.1 hδ
  · rw [(l2 g).1, ← e]; exact ((((l2 g).2.2.2 β hβ).2 τ h.src).2.2 _ hδ).symm

end ShimuraZilberPink.PS
