import Functoriality.SmallRank.GaloisRepresentations.DworkResidualMatching.Defs
import Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.NodalReduction
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial
noncomputable section
namespace DworkFamily.R
open PolarisedDeformation
namespace Z
theorem gal_sup {M L : Fld} {g : G} (h : g ∈ Gal (M ⊔ L)) : g ∈ Gal M ∧ g ∈ Gal L :=
  ⟨IntermediateField.fixingSubgroup_antitone le_sup_left h, IntermediateField.fixingSubgroup_antitone le_sup_right h⟩
theorem gal_le {M L : Fld} (hl : M ≤ L) {g : G} (h : g ∈ Gal L) : g ∈ Gal M :=
  IntermediateField.fixingSubgroup_antitone hl h
theorem adjoint_eq_one_of_isTargetRep {L : Fld} {S : Sg (kp L)} {n q : ℕ} [Fact q.Prime] {B : PolarisedRepWithAdjoint S L n (kl q)} {T : Rep n (kl q)}
    {om : G →* (kl q)ˣ} (h : IsTargetRep B T om) (k : FunctionFieldGaloisGroup (kp L)) (hk : S.σ k = 1) : B.Ad k = 1 := by
  have h1 : S.σ k ∈ Gal L := hk ▸ one_mem _
  have h2 : T 1 = 1 := by
    have := h.hom 1 (one_mem _) 1 (one_mem _)
    rw [mul_one] at this
    exact (left_eq_mul.mp this)
  apply Equiv.ext; intro M
  rw [B.adi k h1, h.hρ k h1, hk, h2]
  simp [C.inn]
theorem dec_conj {P : Ideal Zb} {s g : G} (h : g ∈ Dec (s • P)) : s⁻¹ * g * s ∈ Dec P := by
  have h' : g • s • P = s • P := h
  show (s⁻¹ * g * s) • P = P
  rw [mul_smul, mul_smul, h', inv_smul_smul]
theorem conj_mem_inertia_of_mem_smul {P : Ideal Zb} {s g : G} (h : g ∈ Ine (s • P)) : s⁻¹ * g * s ∈ Ine P := by
  intro x
  have := h (s • x)
  have h2 : g • s • x - s • x ∈ s • P := this
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem] at h2
  simpa [smul_sub, mul_smul] using h2
theorem iso_tw {n : ℕ} {K : Type} [Field K] (H : Subgroup G) (r r' : Rep n K) (X : GL (Fin n) K) (η : G → Kˣ)
    (h : Iso H (TensorProductLifting.tw (fun τ => X * r τ * X⁻¹) η) r') : Iso H (TensorProductLifting.tw r η) r' := by
  obtain ⟨Y, hY⟩ := h
  refine ⟨Y * X, fun g hg => ?_⟩
  rw [hY g hg]
  have : ∀ Z : GL (Fin n) K, TensorProductLifting.dg (fun _ => η) g * Z = Z * TensorProductLifting.dg (fun _ => η) g := by
    intro Z; apply Units.ext
    ext i j
    simp [TensorProductLifting.dg, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]
  simp only [TensorProductLifting.tw, mul_inv_rev, mul_assoc]
  rw [← mul_assoc _ X, this X, mul_assoc]
end Z
open Z
end DworkFamily.R
