import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.Statement
import Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.Statement
import ForMathlib.Compatibility.MemLp
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.TwistFrobeniusPolynomials
import Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UnramifiedQuotient
import Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.StableLattice
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial IsDedekindDomain
noncomputable section
namespace TotallyRealModularity.GoodModelTransport
open TotallyRealModularity.G TotallyRealModularity.ResidualTwistData
variable {l : ℕ} [Fact l.Prime]

theorem ind_ex (j : Qb →+* Ql l) : ∃ P : Ideal Zb, P.IsMaximal ∧ (l : Zb) ∈ P ∧ ∀ x : Zb, x ∈ P ↔ ‖j x‖ < 1 := by
  let P₀ : Ideal Zb :=
    { carrier := {x | ‖j x‖ < 1}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_add] at *
        exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha hb)
      zero_mem' := by simp
      smul_mem' := fun c x hx => by
        simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul, norm_mul] at *
        exact mul_lt_one_of_nonneg_of_lt_one_right (LocalLiftingRing.B.norm_int j c) (norm_nonneg _) hx }
  have m : ∀ x, x ∈ P₀ ↔ ‖j x‖ < 1 := fun _ => Iff.rfl
  have pr : P₀.IsPrime := ⟨by rw [Ne, Ideal.eq_top_iff_one, m]; simp, fun {a b} hab => by
    by_contra! c
    simp only [m, map_mul, norm_mul, not_lt] at hab c
    exact absurd hab (not_lt.2 (one_le_mul_of_one_le_of_one_le c.1 c.2))⟩
  have hp : (l : Zb) ∈ P₀ := by rw [m]; simpa using LocalLiftingRing.B.norm_p (p := l)
  have mx : P₀.IsMaximal := by
    refine CompatibilityTheory.Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := ℤ) _ ?_
    refine (Ideal.IsPrime.comap _).isMaximal fun c => ?_
    have : (l : ℤ) ∈ P₀.comap (algebraMap ℤ Zb) := by simpa using hp
    rw [c] at this
    exact (Fact.out : l.Prime).ne_zero (by simpa using this)
  exact ⟨P₀, mx, hp, m⟩

end TotallyRealModularity.GoodModelTransport
end
end
