import AbelianVarieties.PadicPeriodBound.SiegelFamilies.Isogenies.IntegralMatrix
import AbelianVarieties.PadicPeriodBound.SiegelFamilies.Conclusion.FrameShape
import AbelianVarieties.PadicPeriodBound.SiegelFamilies.Assembly.Fields
import AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.KleinSystems.Jets

open Complex Matrix MvPolynomial Filter Topology
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.P
open Raw Q
variable {K₀ : IntermediateField ℚ ℂ} {n g l : ℕ} {Φ : Raw K₀ n g} {Z : Lin n g} {c : Fin g → ℕ} {τ τ' : Fin n → ℂ} {φ : Mx g ℤ} {V : Type}

variable {Γ : Subring (V → ℂ)} {F G : V → ℂ → ℂ}
lemma sim_unit {M : Mx g ℂ} {μ : ℂ} (h0 : μ ≠ 0) (h : Mᵀ * StandardAlternatingMatrix₂ ℂ g * M = μ • StandardAlternatingMatrix₂ ℂ g) : IsUnit M.det :=
  isUnit_det_of_left_inverse (B := -μ⁻¹ • (StandardAlternatingMatrix₂ ℂ g * (Mᵀ * StandardAlternatingMatrix₂ ℂ g))) (by
    rw [Matrix.smul_mul, Matrix.mul_assoc, h, Matrix.mul_smul, symplecticForm_mul_self_eq_neg_one, smul_smul, neg_mul, inv_mul_cancel₀ h0]; simp)
lemma per_sim (h : Pre Φ) (k : τ ∈ Φ.T) : (Φ.per τ)ᵀ * StandardAlternatingMatrix₂ ℂ g * Φ.per τ = (2 * Real.pi * I : ℂ)⁻¹ • StandardAlternatingMatrix₂ ℂ g := by
  have := (h.dom.2.2 τ k).2
  rw [AH.Leg, transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul] at this
  rw [← smul_right_injective _ two_pi_I_ne_zero this, inv_smul_smul₀ two_pi_I_ne_zero, smul_right_injective _ two_pi_I_ne_zero this]
lemma per_unit (h : Pre Φ) (k : τ ∈ Φ.T) : IsUnit (Φ.per τ).det := sim_unit (inv_ne_zero two_pi_I_ne_zero) (per_sim h k)
theorem jets_reg [Fact l.Prime] (hS : Std Φ Z c) (hF : Φ.Fam l) (i) : (fun t : Φ.T => Φ.θ i t 0) ∈ RegK Φ K₀ ∧ (∀ k, (fun t : Φ.T => pd k (Φ.θ i t) 0) ∈ RegK Φ K₀) ∧
    ∀ j k, (fun t : Φ.T => pd j (pd k (Φ.θ i t)) 0) ∈ RegK Φ K₀ := by
  obtain ⟨X, hX⟩ := tow_gen (⟨hF, le_rfl, hS.fin⟩ : LG.Std Φ K₀ l) 0
  have h0 : ∀ i, (fun t : Φ.T => Φ.θ i t 0) ∈ RegK Φ K₀ := fun i => by
    obtain ⟨a, r, e⟩ := hF.zero
    exact (brgRow K₀ n g Φ hF.b_dvd.2.1 _).2 ⟨_, (a i).2, fun t => (e t t.2).1 i⟩
  have h1 : LG.LevelRing Φ K₀ (l ^ 0) ≤ RegK Φ K₀ := Subring.closure_le.2 (by
    rintro _ (h | rfl | ⟨m, i, rfl⟩)
    · exact h
    · rw [show ze Φ (l ^ 0) = 1 from funext fun t => by simpa [ze] using expTwoPiI_intCast₂ 1]
      exact one_mem (RegK Φ K₀)
    · have := thetaJet_level_smul hF (pow_ne_zero 0 (Fact.out : l.Prime).ne_zero) m
      rw [show ((l ^ 0 : ℕ) : ℤ) • m = m by simp] at this
      rw [this, thetaJet_zero]
      simp only [torsionThetaValue_zero]
      exact h0 i)
  have h2 : ∀ α : Fin g →₀ ℕ, (fun t : Φ.T => α.toMultiset.toList.foldr pd (Φ.θ i t) 0) ∈ RegK Φ K₀ := fun α => by
    convert h1 (hX ▸ X.fibreDerivative_mem 0 i α) using 1
    funext t
    rw [thetaJet_apply, show Φ.Ψ i (rq (l ^ 0) (8 • 0)) t = Φ.θ i t from funext fun z => by
      rw [show rq (l ^ 0) (8 • (0 : Fin (g + g) → ℤ)) = 0 from funext fun s => by simp [rq]]; simp [Raw.Ψ]]
    rfl
  refine ⟨h0 i, fun k => by simpa using h2 (Finsupp.single k 1), fun j k => ?_⟩
  have := h2 (Finsupp.single j 1 + Finsupp.single k 1)
  have p : (Finsupp.toMultiset (Finsupp.single j 1 + Finsupp.single k 1)).toList.Perm [j, k] := Multiset.coe_eq_coe.1 (by simp; rfl)
  rcases List.perm_pair.1 p with e | e <;> rw [e] at this
  · exact this
  · convert this using 1
    exact funext fun t => partialDeriv_comm₂ (function_is_analytic hF t.2 i) _ _ _

end MumfordTateTateForms.LG.LevelRing.P
