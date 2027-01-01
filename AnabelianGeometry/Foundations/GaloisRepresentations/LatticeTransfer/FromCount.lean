import Mathlib
import ForMathlib.Compatibility.MemLp
import AnabelianGeometry.Foundations.Statements.CurveModels.Part08
noncomputable section
open Classical Filter Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis Fx)
def TorsionBasisMatrixStatement : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω F : Type) [Field Ω] [Field F] [Algebra Ω F] (T : PicardTorsionBasis l Ω F) (φ : Pic Ω F →+ Pic Ω F) (v : Fin T.w → ℚ_[l]),
  φ (T.b v) = T.b (mq T φ v)
theorem sequence_lift_unique {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r : ℕ} {R Ω κ F : Type} [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F]
    {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F} {S : Sv P r} (X : ModelInDiscsAtInfinity M τ S.C) {y : ℕ → Pic Ω F} {z z' : S.Z}
    (h : X.PicardSequenceMapsTo y z) (h' : X.PicardSequenceMapsTo y z') : z = z' := by
  ext n
  obtain ⟨h1, e1⟩ := h n
  obtain ⟨h2, e2⟩ := h' n
  exact e1.trans e2.symm
theorem isInSaturation_map_of_mem_closure {H H' : Type} [AddCommGroup H] [AddCommGroup H'] (L : AddSubgroup H') (G : Set H) (F : H →+ H')
    (hG : ∀ x ∈ G, IsInSaturation L (F x)) : ∀ x ∈ AddSubgroup.closure G, IsInSaturation L (F x) := by
  intro x hx
  induction hx using AddSubgroup.closure_induction with
  | mem x h => exact hG x h
  | zero => exact ⟨1, one_ne_zero, by simp [L.zero_mem]⟩
  | add x y _ _ h1 h2 =>
    obtain ⟨N1, hN1, e1⟩ := h1
    obtain ⟨N2, hN2, e2⟩ := h2
    refine ⟨N1 * N2, mul_ne_zero hN1 hN2, ?_⟩
    rw [map_add, smul_add]
    refine L.add_mem ?_ ?_
    · rw [mul_comm, mul_smul]; exact L.zsmul_mem e1 N2
    · rw [mul_smul]; exact L.zsmul_mem e2 N1
  | neg x _ h =>
    obtain ⟨N, hN, e⟩ := h
    exact ⟨N, hN, by rw [map_neg, smul_neg]; exact L.neg_mem e⟩
end PadicSections.G.LocalCurveModels
