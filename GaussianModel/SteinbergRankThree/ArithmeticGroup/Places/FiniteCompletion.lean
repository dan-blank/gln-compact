import GaussianModel.SteinbergRankThree.ArithmeticGroup.Places.Basic
import GaussianModel.SteinbergRankThree.ArithmeticGroup.Places.CubicForm
import GaussianModel.SteinbergRankThree.ArithmeticGroup.Places.PadicCompletion
import GaussianModel.SteinbergRankThree.ArithmeticGroup.SimpleAlgebra

noncomputable section

namespace SteinbergRankThree.Places

open NumberField IsDedekindDomain GaussianFoundations.Ideles Filter Topology Matrix Function

variable {K : Type} [NontriviallyNormedField K]

variable [Datum]

section
variable [Algebra E K]

private theorem reducedNorm_eq_algebraMap_mul (x : Alg K) : reducedNorm₂ x = algebraMap E K 6⁻¹ * (trd x ^ 3 - 3 * trd x * trd (x ^ 2) + 2 * trd (x ^ 3)) := rfl

theorem isCubic_reducedNorm : IsCubic (reducedNorm₂ (R := K)) := by
  let B := (LinearMap.mul K (Alg K)).compr₂ trd
  refine ⟨algebraMap E K 6⁻¹ • (trd.smulRight (trd.smulRight trd) + (-3 : K) • trd.smulRight B + (2 : K) • (LinearMap.mul K (Alg K)).compr₂ B), fun x => ?_⟩
  simp [reducedNorm_eq_algebraMap_mul, B, pow_succ]; ring

theorem reducedNorm_algebraMap_add (t : K) (x : Alg K) : reducedNorm₂ (algebraMap K _ t + x) = t ^ 3 + trd x * t ^ 2 + reducedMiddleCoeff x * t + reducedNorm₂ x := by
  have := charZero_of_injective_algebraMap (algebraMap E K).injective
  simp [reducedNorm_eq_algebraMap_mul, reducedMiddleCoeff, Algebra.algebraMap_eq_smul_one t, pow_succ, mul_add, add_mul, map_ofNat]; ring

theorem det_algEquiv (ρ : Alg K ≃ₐ[K] M3 K) (x) : (ρ x).det = reducedNorm₂ x := det_eq_reducedNorm (ρ : Alg K →+* M3 K) (.id K) (by simp) x
theorem exists_reducedNorm_eq [IsUltrametricDist K] [ProperSpace K] {π : K} (p : π ≠ 0) (d : ∀ y : K, y ≠ 0 → ∃ n : ℤ, ‖y‖ = ‖π‖ ^ n) (a : K) : ∃ x, reducedNorm₂ x = a := by
  by_cases! h : ∃ x : Alg K, reducedNorm₂ x = 0 ∧ x ≠ 0
  · obtain ⟨x, z, n⟩ := h
    obtain ⟨ρ⟩ := Alg.nonempty_algEquiv n z
    exact ⟨ρ.symm (diagonal (Pi.mulSingle 0 a)), by simp [← det_algEquiv ρ]⟩
  have c : IsCubic fun u : Fin 10 → K => reducedNorm₂ ((Alg.coords (R := K)).symm fun i => u i.succ) + -a * u 0 ^ 3 :=
    (isCubic_reducedNorm.comp ((Alg.coords (R := K)).symm.toLinearMap ∘ₗ LinearMap.funLeft K K Fin.succ)).add ((isCubic_cube (-a)).comp (.proj (φ := fun _ : Fin 10 => K) 0))
  obtain ⟨u, z, n⟩ := c.exists_zero (by fun_prop) (by simp) p d
  have : u 0 ≠ 0 := fun e => n (funext (Fin.cases e (congrFun ((Alg.coords (R := K)).symm.map_eq_zero_iff (x := fun i => u i.succ) |>.1 (h _ (by simpa [e] using z))))))
  exact ⟨(u 0)⁻¹ • Alg.coords.symm fun i => u i.succ, by rw [reducedNorm_smul, eq_neg_of_add_eq_zero_left z]; field_simp⟩

end

theorem reducedNorm_surjective_completion (v : Place E) : Surjective (reducedNorm₂ (R := v.adicCompletion E)) :=
  have : ‖(algebraMap E (v.adicCompletion E) (uniformiser v))⁻¹‖ = pnorm v := by rw [norm_inv, norm_uniformiser, inv_inv]
  exists_reducedNorm_eq (norm_pos_iff.1 ((pnorm_pos v).trans_eq this.symm)) fun _ n => by rw [this]; exact exists_norm_eq_zpow n

end SteinbergRankThree.Places
