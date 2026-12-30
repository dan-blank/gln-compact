import AbelianVarieties.MumfordTate.TateForms.GaloisRepresentations.TateForms.Rational
import AbelianVarieties.MumfordTate.TateForms.GaloisRepresentations.TorsionRepresentations.LongOrbits
import AbelianVarieties.MumfordTate.TateForms.Motives.HodgeTensors.HodgeFormCriterion
import AbelianVarieties.MumfordTate.TateForms.Motives.HodgeTensors.Eigenbasis

open Complex Matrix

namespace MumfordTateTateForms

variable {g : ℕ}

variable {n : ℕ} {V A : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup A]

theorem tateMatrix_intertwine_lattice_basis_change (u : V →+ A) (b : Module.Basis (Fin n) ℤ u.ker) (L : (Fin n → ℝ) ≃ₗ[ℝ] V)
    (h₁ : ∀ x, u (L x) = 0 → ∀ a, ∃ m : ℤ, x a = m) :
    ∃ M : Matrix (Fin n) (Fin n) ℤ, (∀ a j, L.symm (b j) a = M a j) ∧ M.det ≠ 0 ∧ ∀ (l : ℕ) [Fact l.Prime] (φ : A →+ A)
      (R R' : Matrix (Fin n) (Fin n) ℤ_[l]), IsTateMatrix u (fun i => (b i : V)) l φ R →
      (∀ ν, ∃ U : Matrix (Fin n) (Fin n) ℤ,
        U.map (Int.cast : ℤ → ZMod (l ^ ν)) = R'.map (PadicInt.toZModPow ν) ∧
        ∀ m : Fin n → ℤ, φ (u (L fun a => (m a : ℝ) / (l ^ ν : ℕ)))
          = u (L fun a => ((U *ᵥ m) a : ℝ) / (l ^ ν : ℕ))) →
      R' * M.map (↑) = M.map (↑) * R := by
  have ex : ∀ a j, ∃ m : ℤ, L.symm (b j) a = m := fun a j =>
    h₁ _ (by rw [L.apply_symm_apply]; exact (b j).2) a
  choose M hM using ex
  have hL : ∀ (t : ℝ) (c : Fin n → ℤ), (L fun a => (((Matrix.of M) *ᵥ c) a : ℝ) / t)
      = t⁻¹ • ∑ i, c i • (b i : V) := fun t c => by
    rw [← L.eq_symm_apply, map_smul, map_sum]
    funext a
    simp only [map_zsmul, Pi.smul_apply, Finset.sum_apply, hM, Matrix.mulVec, dotProduct,
      Matrix.of_apply, smul_eq_mul, zsmul_eq_mul]
    push_cast
    rw [div_eq_inv_mul]
    simp [mul_comm, hM]
  refine ⟨Matrix.of M, hM, fun h => ?_, fun l _ φ R R' hR hU => ?_⟩
  · obtain ⟨c, hc, h0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
    have e := hL 1 c
    rw [h0] at e
    have e' : ∑ i, c i • b i = 0 := by
      apply Subtype.ext
      push_cast
      have z : (fun a : Fin n => (((0 : Fin n → ℤ) a : ℤ) : ℝ) / 1) = 0 := by funext a; simp
      rw [z, map_zero, inv_one, one_smul] at e
      exact e.symm
    exact hc (funext (Fintype.linearIndependent_iff.1 b.linearIndependent c e'))
  · ext1 a j
    refine PadicInt.ext_of_toZModPow.1 fun ν => ?_
    obtain ⟨U, hU1, hU2⟩ := hU ν
    have hN : l ^ ν ≠ 0 := pow_ne_zero _ (Fact.out : l.Prime).ne_zero
    have hN' : ((l ^ ν : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hN
    haveI : NeZero (l ^ ν) := ⟨hN⟩
    have e := hU2 (Matrix.of M *ᵥ Pi.single j 1)
    have s : ∑ i, (Pi.single j 1 : Fin n → ℤ) i • (b i : V) = b j := by
      simp [Pi.single_apply]
    rw [hL, s, (tateMatrix_iff_forall_toZModPow ..).1 hR ν j, ← hL, ← sub_eq_zero, ← map_sub, ← map_sub] at e
    obtain ⟨m, hm⟩ := h₁ _ e a
    rw [Pi.sub_apply, ← sub_div, div_eq_iff hN', ← Int.cast_natCast (R := ℝ) (l ^ ν),
      ← Int.cast_sub, ← Int.cast_mul, Int.cast_inj] at hm
    have e2 := congrArg (Int.cast : ℤ → ZMod (l ^ ν)) hm
    rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero, Int.cast_sub,
      sub_eq_zero, Matrix.mulVec_single_one] at e2
    have hU3 : ∀ i, ((U a i : ℤ) : ZMod (l ^ ν)) = PadicInt.toZModPow ν (R' a i) := fun i =>
      congrFun (congrFun hU1 a) i
    simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul, Int.cast_natCast,
      ZMod.natCast_zmod_val, hU3, Matrix.col_apply] at e2
    simp only [Matrix.mul_apply, map_sum, map_mul, Matrix.map_apply, map_intCast]
    exact e2.symm


end MumfordTateTateForms
