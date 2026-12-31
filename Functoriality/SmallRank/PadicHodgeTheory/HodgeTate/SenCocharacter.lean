import Functoriality.SmallRank.PadicHodgeTheory.HodgeTate.Eigenbasis
import Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.Statement
open scoped TensorProduct Matrix Classical
open Finset PadicHodge MvPolynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace WeilDeligneTheory.S
variable {p : ℕ} [Fact p.Prime]
def ec (g : Γ p) : ℂ_[p]ˣ := Units.map (io (p := p)).toMonoidHom (epsL g)
theorem embedding_cyclotomic_zpow (g : Γ p) (i : ℤ) : io ((epsL g ^ i : (Qp p)ˣ) : Qp p) = (ec g ^ i : ℂ_[p]ˣ) := by
  rw [ec, ← map_zpow]; rfl
theorem fix_fld (hX : T.Trans p) {n} {H : Subgroup (Γ p)} {ρ : LRep p n} (h : IsRepL H ρ) :
    ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ ∀ g ∈ U, ∀ u ∈ H, (ρ u).val.map g = (ρ u).val := by
  obtain ⟨X, hX1⟩ := hX.lat n H ρ h
  obtain ⟨E, ρ', -, e1, e2⟩ := hX.fld n H _ ⟨h.1, fun a ha b hb => by simp [h.2.1 a ha b hb, mul_assoc],
    (continuousOn_const.mul h.2.2).mul continuousOn_const⟩ hX1 ⊥ inferInstance
  refine ⟨E.fixingSubgroup ⊓ ⨅ z : Fin n × Fin n, MulAction.stabilizer _ (X.val z.1 z.2), ?_, fun g hg u hu => ?_⟩
  · rw [Subgroup.coe_inf, Subgroup.coe_iInf]
    exact E.fixingSubgroup_isOpen.inter (isOpen_iInter_of_finite fun _ => open_stab _)
  · have a : X.val.map g = X.val := by ext i j; exact Subgroup.mem_iInf.1 hg.2 (i, j)
    have b : (X * ρ u * X⁻¹).val.map g = (X * ρ u * X⁻¹).val := by
      rw [← e2 u hu]; ext i j
      exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg.1 _ ((ρ' u).val i j).2.1
    have c := congrArg (fun Z : Matrix _ _ _ => Z.map g) (show (X * ρ u * X⁻¹).val * X.val = X.val * (ρ u).val by simp)
    simp only [Matrix.map_mul, a, b] at c
    exact X.isUnit.mul_left_cancel (c.symm.trans (by simp))
theorem eigen (hT : T.Tate p) (hX : T.Trans p) {n} {H : Subgroup (Γ p)} {ρ : LRep p n} (h : IsRepL H ρ) {M}
    (h1 : HasHT H ρ 1 M) (h2 : M.card = n) : ∃ (a : Fin n → ℤ) (A : GL (Fin n) ℂ_[p]) (U : Subgroup (Γ p)),
    IsOpen (U : Set (Γ p)) ∧ U ≤ H ∧ univ.val.map a = M ∧ ∀ g ∈ U, ∀ u ∈ U, ∀ i j,
      σC g ((A⁻¹.val * (ρ (g⁻¹ * u)).val.map io) i j) =
        (ec g ^ a i : ℂ_[p]ˣ) * (A⁻¹.val * (ρ u).val.map io) i j := by
  obtain ⟨a, A, U, u1, u2, u3, u4⟩ := ht_basis hT h.1 h1 h2
  obtain ⟨U', v1, v2⟩ := fix_fld hX h
  refine ⟨a, A, U ⊓ U', u1.inter v1, inf_le_left.trans u2, u3, fun g hg u hu i j => ?_⟩
  have m := H.mul_mem (H.inv_mem (u2 hg.1)) (u2 hu.1)
  have e1 : ((ρ (g⁻¹ * u)).val.map io).map (σC g) = (ρ (g⁻¹ * u)).val.map io := by
    conv_rhs => rw [← v2 g hg.2 _ m]
    ext; exact galois_action_embedding_comm _ _
  have e2 : (ρ u).val = (ρ g).val * (ρ (g⁻¹ * u)).val := by
    rw [← Units.val_mul, ← h.2.1 _ (u2 hg.1) _ m, mul_inv_cancel_left]
  have e3 : A⁻¹.val.map (σC g) = Matrix.diagonal (fun i => io ((epsL g ^ a i : (Qp p)ˣ) : Qp p)) * A⁻¹.val *
      (ρ g).val.map io := by
    have k : A⁻¹.val.map (σC g) * A.val.map (σC g) = 1 := by rw [← Matrix.map_mul]; simp
    have k2 := mul_eq_one_comm.1 (show A⁻¹.val * (ρ g).val.map io * A.val.map (σC g) * Matrix.diagonal _ = 1 by
      rw [mul_assoc, mul_assoc, ← mul_assoc (Matrix.map _ _), u4 g hg.1]; simp)
    rw [← one_mul (Matrix.map _ _), ← k2]
    simp only [mul_assoc, mul_eq_one_comm.1 k, mul_one]
  rw [← Matrix.map_apply (f := σC g), Matrix.map_mul, e1, e3, e2, Matrix.map_mul, mul_assoc, mul_assoc,
    Matrix.diagonal_mul, embedding_cyclotomic_zpow]
theorem descend {τ : Type} [Finite τ] (z : τ → ℂ_[p]) :
    ∃ x : τ → Qp p, ∀ P : MvPolynomial τ (Qp p), aeval z P = 0 → eval x P = 0 := by
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal (RingHom.ker (aeval z : MvPolynomial τ (Qp p) →ₐ[Qp p] ℂ_[p]))
    (RingHom.ker_ne_top _)
  obtain ⟨x, rfl⟩ := isMaximal_iff_eq_vanishingIdeal_singleton.1 hm
  exact ⟨x, fun P hP => by simpa using (mem_vanishingIdeal_singleton_iff _ _).1 (hle hP)⟩
end WeilDeligneTheory.S
