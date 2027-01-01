import Mathlib
import ForMathlib.Compatibility.MemLp
import AnabelianGeometry.Foundations.GaloisRepresentations.EquivariantCorrespondence.FixedPowers
import AnabelianGeometry.Foundations.GaloisRepresentations.TateModuleLift.StableActions
noncomputable section
open Classical Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Ac OnK PicardTorsionBasis Fx)
theorem exists_family_sum_eq_weighted_sum {R ι A B C : Type} [CommRing R] [Fintype ι] [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module R A] [Module R B] [Module R C] (c : ι → ℤ) (hc : ∀ s, c s ≠ 0) (Jsum : ι → A →ₗ[R] B) (Jp : ι → B →ₗ[R] C)
    (Pr : (A →ₗ[R] B) → (B →ₗ[R] C) → Prop) (hP : ∀ s, Pr (Jsum s) (Jp s)) (hneg : ∀ J J', Pr J J' → Pr (-J) J') :
    ∃ (Nb : ℤ) (tt : ι → ℤ), Nb ≠ 0 ∧ (∀ s, tt s * c s = Nb) ∧ ∃ (m : ℕ) (J : Fin m → A →ₗ[R] B) (J' : Fin m → B →ₗ[R] C),
      (∀ i, Pr (J i) (J' i)) ∧ ∀ z, ∑ i, J' i (J i z) = ∑ s, tt s • Jp s (Jsum s z) := by
  set Nb : ℤ := ∏ s, c s ^ 2 with hNb
  have hNb0 : Nb ≠ 0 := Finset.prod_ne_zero_iff.mpr fun s _ => pow_ne_zero _ (hc s)
  have hdvd : ∀ s, c s ∣ Nb := fun s =>
    dvd_trans (dvd_pow_self _ two_ne_zero) (Finset.dvd_prod_of_mem _ (Finset.mem_univ s))
  let tt : ι → ℤ := fun s => Nb / c s
  have htt : ∀ s, tt s * c s = Nb := fun s => Int.ediv_mul_cancel (hdvd s)
  let Ix := Σ s : ι, Fin (tt s).natAbs
  let Jt : Ix → A →ₗ[R] B := fun p => if 0 < tt p.1 then Jsum p.1 else -Jsum p.1
  have hPt : ∀ p : Ix, Pr (Jt p) (Jp p.1) := by
    intro p
    by_cases hp : 0 < tt p.1
    · simp only [Jt, if_pos hp]; exact hP p.1
    · simp only [Jt, if_neg hp]; exact hneg _ _ (hP p.1)
  have hsum : ∀ z, ∑ p : Ix, Jp p.1 (Jt p z) = ∑ s, tt s • Jp s (Jsum s z) := by
    intro z
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun s _ => ?_
    show ∑ _y : Fin (tt s).natAbs, Jp s ((if 0 < tt s then Jsum s else -Jsum s) z) = _
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    by_cases hp : 0 < tt s
    · simp only [if_pos hp]
      rw [← natCast_zsmul, Int.natAbs_of_nonneg hp.le]
    · simp only [if_neg hp, LinearMap.neg_apply, map_neg, smul_neg]
      have : tt s = -((tt s).natAbs : ℤ) := by omega
      rw [show tt s • (Jp s) ((Jsum s) z) = -(((tt s).natAbs : ℤ) • (Jp s) ((Jsum s) z)) by
        conv_lhs => rw [this]
        rw [neg_smul], natCast_zsmul]
  let e := Fintype.equivFin Ix
  refine ⟨Nb, tt, hNb0, htt, Fintype.card Ix, fun i => Jt (e.symm i), fun i => Jp (e.symm i).1, fun i => hPt _, fun z => ?_⟩
  rw [← hsum z]
  exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)

end PadicSections.G.LocalCurveModels
