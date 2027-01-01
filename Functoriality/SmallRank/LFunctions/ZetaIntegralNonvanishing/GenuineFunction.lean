import Functoriality.SmallRank.LFunctions.ZetaIntegralNonvanishing.FinitenessAndLevel
import Functoriality.SmallRank.AutomorphicForms.PoincareSeries.MinkowskiPairingBruhat
import Functoriality.SmallRank.AutomorphicForms.GenuineSections.FinitenessAndBounds
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
noncomputable section
namespace SymplecticTransfer.E5
open AdelicSymplecticBasics AdelicThetaCover E4
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
  {ψ : GlobalAddCharacter F S0} {C : SemilocalMetaplecticCovers ψ n} {M : Mps ψ n}
def Dec (m : Pf F S0 → ℕ) (h : FiniteAdelicSymplecticGroup F S0 n) (a : FiniteAdelicGL₅ F S0 n) : Prop := ∃ b, ∃ j ∈ KfG S0 n m, h = mS a * nS b * j
theorem Dec.P {m} {h : FiniteAdelicSymplecticGroup F S0 n} {a} (x : Dec m h a) (a' b') : Dec m (mS a' * nS b' * h) (a' * a) := by
  obtain ⟨b, j, hj, rfl⟩ := x
  exact ⟨symCongruence (a⁻¹).val b' + b, j, hj, by
    rw [siegelUnipotent_add₂, siegelLevi_mul, mul_assoc (mS a') (mS a), ← mul_assoc (mS a), ← siegelUnipotent_mul_siegelLevi]; simp only [mul_assoc]⟩
theorem Dec.K {m} {h : FiniteAdelicSymplecticGroup F S0 n} {a} (x : Dec m h a) {k} (hk : k ∈ KfG S0 n m) : Dec m (h * k) a := by
  obtain ⟨b, j, hj, rfl⟩ := x
  exact ⟨b, j * k, mul_mem hj hk, mul_assoc _ _ _⟩
section
variable (m : Pf F S0 → ℕ) (κ : Matrix (Fin n) (Fin n) (RR F S0) → ℂ)
open Classical in
def F0 (V : AdelicGL F S0 (Fin n) → ℂ) (x : GA F S0 n) : ℂ := if ∃ a, Dec m x.2 a then
  (Cell n (RR F S0)).indicator (fun g => κ (piC g) * V (openCellLeviPart g, Classical.epsilon (Dec m x.2))) (toR.symm x.1) else 0
variable {m κ} {V : AdelicGL F S0 (Fin n) → ℂ}
variable (hV : ∀ k ∈ KfL S0 (Fin n) m, ∀ a, V (a * (1, k)) = V a)
include hV
end
end SymplecticTransfer.E5
end
end
