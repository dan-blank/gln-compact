import Functoriality.SmallRank.PadicHodgeTheory.HodgeTate.Eigenbasis
import Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.Statement
open scoped TensorProduct Matrix Classical
open Finset PadicHodge MvPolynomial
noncomputable section
namespace WeilDeligneTheory.S
variable {p : ℕ} [Fact p.Prime]
def ec (g : Γ p) : ℂ_[p]ˣ := Units.map (io (p := p)).toMonoidHom (epsL g)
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
end WeilDeligneTheory.S
