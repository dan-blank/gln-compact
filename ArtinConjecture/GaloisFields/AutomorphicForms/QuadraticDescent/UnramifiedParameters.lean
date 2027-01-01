import Mathlib
import ArtinConjecture.GaloisFields.Families.Statements.Defs
import ArtinConjecture.GaloisFields.Statements.HidaFamilies.Loci
import ArtinConjecture.GaloisFields.Statements.AutomorphicHypotheses.Basic
import ArtinConjecture.GaloisFields.Statements.CuspidalCohomology.Basic
import ArtinConjecture.GaloisFields.Families.Statements.BaseChangeAndAxis
import ArtinConjecture.GaloisFields.Assembly.MainTheorems.AlgebraicClosurePlaces
import ArtinConjecture.GaloisFields.LFunctions.LocalConstants.ArtinRestriction
import ArtinConjecture.GaloisFields.Assembly.BaseChange.DegreeOneTowers
import ArtinConjecture.GaloisFields.AutomorphicForms.BaseChangeFibres.UnramifiedCharacters
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain
open scoped Classical Matrix
noncomputable section
namespace ArtinGaloisProofs.QuadraticDescentOffP
open LocalCorrespondence (WD)
open ArtinGaloisProofs.DegreeOneTowerBaseChange (rho_one inv_top im_deg0)

variable {x y : LocalCorrespondence.LF} {n : ℕ}

theorem deg_lin (hL : LocalCorrespondence.LLC) (e : LocalCorrespondence.Ext x y) {Φ : y.W} (hΦ : LocalCorrespondence.LF.deg Φ = -1) {w0 : x.W} (hi0 : e.Im Φ w0)
    (w' : y.W) (w : x.W) (hi : e.Im w' w) : LocalCorrespondence.LF.deg w = -LocalCorrespondence.LF.deg w' * LocalCorrespondence.LF.deg w0 := by
  have hmul : ∀ a b c d, e.Im a b → e.Im c d → e.Im (a * c) (b * d) := fun a b c d h1 h2 z => by
    show e.b (b.1.1 (d.1.1 z)) = a.1.1 (c.1.1 (e.b z))
    rw [h1, h2]
  have hinv : ∀ a b, e.Im a b → e.Im a⁻¹ b⁻¹ := fun a b h1 z => by
    show e.b (b.1.1.symm z) = a.1.1.symm (e.b z)
    rw [eq_comm, AlgEquiv.symm_apply_eq, ← h1, AlgEquiv.apply_symm_apply]
  have hone : e.Im 1 1 := fun z => rfl
  have hnat : ∀ k : ℕ, e.Im (Φ ^ k) (w0 ^ k) := fun k => by
    induction k with
    | zero => simpa using hone
    | succ k ih => rw [pow_succ, pow_succ]; exact hmul _ _ _ _ ih hi0
  have hint : ∀ k : ℤ, e.Im (Φ ^ k) (w0 ^ k) := fun k => by
    rcases k with k | k
    · rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_natCast]; exact hnat k
    · rw [zpow_negSucc, zpow_negSucc]; exact hinv _ _ (hnat _)
  have hdz : ∀ {z : LocalCorrespondence.LF} (a : z.W) (k : ℤ), LocalCorrespondence.LF.deg (a ^ k) = k * LocalCorrespondence.LF.deg a := fun {z} a k => by
    show Multiplicative.toAdd ((a.1.2) ^ k) = k * LocalCorrespondence.LF.deg a
    rw [toAdd_zpow, smul_eq_mul]
    rfl
  have hdm : ∀ {z : LocalCorrespondence.LF} (a b : z.W), LocalCorrespondence.LF.deg (a * b) = LocalCorrespondence.LF.deg a + LocalCorrespondence.LF.deg b := fun {z} _ _ => rfl
  have h0 := im_deg0 hL e (hmul _ _ _ _ hi (hint (LocalCorrespondence.LF.deg w'))) (by rw [hdm, hdz, hΦ]; ring)
  rw [hdm, hdz] at h0
  linarith

def uW (z : ℂˣ) : WD x 1 where
  ρ := { toFun := fun w => (BaseChangeFibres.unramifiedCharacter z w : ℂ) • (1 : LocalCorrespondence.Mat 1)
         map_one' := by simp
         map_mul' := fun a b => by simp [map_mul, smul_smul, mul_comm] }
  N := 0
  smooth := by
    have hd : ∀ a b : x.W, LocalCorrespondence.LF.deg (a * b) = LocalCorrespondence.LF.deg a + LocalCorrespondence.LF.deg b := fun _ _ => rfl
    refine isOpen_iff_forall_mem_open.2 fun w hw => ⟨{u | LocalCorrespondence.LF.deg u = LocalCorrespondence.LF.deg w}, fun u hu => ?_,
      (isOpen_discrete {d : Multiplicative ℤ | d.toAdd = LocalCorrespondence.LF.deg w}).preimage
        (continuous_snd.comp continuous_subtype_val), rfl⟩
    show ((z ^ (-LocalCorrespondence.LF.deg u) : ℂˣ) : ℂ) • (1 : LocalCorrespondence.Mat 1) = 1
    rw [show LocalCorrespondence.LF.deg u = LocalCorrespondence.LF.deg w from hu]
    exact hw
  nil := IsNilpotent.zero
  rel := fun _ => by simp
  ss := fun w => by
    show Module.End.IsSemisimple (Matrix.mulVecLin ((BaseChangeFibres.unramifiedCharacter z w : ℂ) • (1 : LocalCorrespondence.Mat 1)))
    rw [show Matrix.mulVecLin ((BaseChangeFibres.unramifiedCharacter z w : ℂ) • (1 : LocalCorrespondence.Mat 1)) =
      (BaseChangeFibres.unramifiedCharacter z w : ℂ) • (LinearMap.id : (Fin 1 → ℂ) →ₗ[ℂ] Fin 1 → ℂ) from by
        ext a i; simp]
    refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero
      (p := Polynomial.X - Polynomial.C (BaseChangeFibres.unramifiedCharacter z w : ℂ)) (Polynomial.irreducible_X_sub_C _).squarefree ?_
    rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
    exact sub_self _

theorem sum_of_unr (hL : LocalCorrespondence.LLC) (V : WD x n) (hV : V.Unr) : ∃ z : Fin n → ℂˣ, WD.IsSum (fun i => uW (z i)) 0 V := by
  obtain ⟨Φ, hΦ⟩ := (hL.2.1.1 x).2.2
  set f := (V.ρ Φ).mulVecLin with hf
  have hint : DirectSum.IsInternal fun μ : ℂ => Module.End.eigenspace f μ :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (Module.End.eigenspaces_iSupIndep f)
      (V.ss Φ).iSup_eigenspace_eq_top
  let B0 := hint.collectedBasis fun μ => Module.finBasis ℂ (Module.End.eigenspace f μ)
  haveI := FiniteDimensional.fintypeBasisIndex B0
  have hcard : Fintype.card (Σ μ : ℂ, Fin (Module.finrank ℂ (Module.End.eigenspace f μ))) = n := by
    rw [← Module.finrank_eq_card_basis B0, Module.finrank_fin_fun]
  let E := Fintype.equivFinOfCardEq hcard
  let B := B0.reindex E
  have hB : ∀ i, V.ρ Φ *ᵥ B i = (E.symm i).1 • B i := fun i => by
    show f (B i) = _
    rw [Module.Basis.reindex_apply]
    exact Module.End.mem_eigenspace_iff.1 (hint.collectedBasis_mem _ _)
  have hne : ∀ i, (E.symm i).1 ≠ 0 := fun i h => B.ne_zero i (by
    have := hB i
    rw [h, zero_smul] at this
    exact Matrix.mulVec_injective_iff_isUnit.2 ((Group.isUnit Φ).map V.ρ) (this.trans (Matrix.mulVec_zero _).symm))
  refine ⟨fun i => Units.mk0 _ (hne i), by simp, fun i => Matrix.of fun a _ => B i a, ?_, fun i => ⟨?_, fun w => ?_⟩⟩
  · rw [eq_top_iff, ← B.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine Submodule.mem_iSup_of_mem i ⟨fun _ => 1, funext fun a => ?_⟩
    simp [Matrix.mulVec, dotProduct]
  · simp [uW, hV.1]
  · have hk : V.ρ w *ᵥ B i = ((Units.mk0 _ (hne i) : ℂˣ) ^ (-LocalCorrespondence.LF.deg w) : ℂˣ).val • B i := by
      let T : Subgroup x.W :=
        { carrier := {u | V.ρ u *ᵥ B i = ((BaseChangeFibres.unramifiedCharacter (Units.mk0 _ (hne i)) u : ℂˣ) : ℂ) • B i}
          one_mem' := by simp
          mul_mem' := fun {p q} hp hq => by
            simp only [Set.mem_setOf_eq] at hp hq ⊢
            rw [map_mul, ← Matrix.mulVec_mulVec, hq, Matrix.mulVec_smul, hp, smul_smul, map_mul, Units.val_mul,
              mul_comm]
          inv_mem' := fun {p} hp => by
            simp only [Set.mem_setOf_eq] at hp ⊢
            have e : V.ρ p⁻¹ *ᵥ (V.ρ p *ᵥ B i) = B i := by
              rw [Matrix.mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mulVec]
            rw [hp, Matrix.mulVec_smul] at e
            rw [map_inv (BaseChangeFibres.unramifiedCharacter (Units.mk0 _ (hne i))) p, Units.val_inv_eq_inv_val,
              eq_inv_smul_iff₀ (Units.ne_zero _)]
            exact e }
      have hΦT : Φ ∈ T := by
        show _ = _
        rw [BaseChangeFibres.unramifiedCharacter_frob _ hΦ]
        exact hB i
      have hd : LocalCorrespondence.LF.deg (w * Φ ^ LocalCorrespondence.LF.deg w) = 0 := by
        show Multiplicative.toAdd ((w.1.2) * (Φ.1.2) ^ LocalCorrespondence.LF.deg w) = 0
        rw [toAdd_mul, toAdd_zpow]
        show LocalCorrespondence.LF.deg w + LocalCorrespondence.LF.deg w • LocalCorrespondence.LF.deg Φ = 0
        rw [hΦ]; simp
      have hT : w * Φ ^ LocalCorrespondence.LF.deg w ∈ T := by
        show _ = _
        rw [rho_one hV.2 hd, BaseChangeFibres.unramifiedCharacter_zero _ _ hd, Matrix.one_mulVec, Units.val_one, one_smul]
      have hwT := T.mul_mem hT (T.inv_mem (T.zpow_mem hΦT (LocalCorrespondence.LF.deg w)))
      rw [mul_inv_cancel_right] at hwT
      exact hwT
    ext a b
    have h1 := congrFun hk a
    rw [Pi.smul_apply, smul_eq_mul] at h1
    have hb : b = 0 := Subsingleton.elim _ _
    subst hb
    show (V.ρ w *ᵥ B i) a = _
    rw [h1]
    simp only [LocalCorrespondence.LF.nrm, uW, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply,
      Matrix.of_apply, Pi.zero_apply, mul_zero, Complex.cpow_zero, one_smul, one_mul, smul_eq_mul]
    rfl

end ArtinGaloisProofs.QuadraticDescentOffP
end
