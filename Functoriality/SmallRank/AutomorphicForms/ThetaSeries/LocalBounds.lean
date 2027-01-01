import Functoriality.SmallRank.AutomorphicForms.ThetaSeries.WeilRepresentation
import Functoriality.SmallRank.LFunctions.Unfolding.ContragredientInvolution
import Functoriality.SmallRank.AutomorphicForms.CellEstimates.GaussExpansion
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
noncomputable section
namespace SymplecticTransfer.AdelicThetaCover
open AdelicSymplecticBasics GlobalWeilRepresentation
section re
variable {n : ℕ} {α : ℝ} (N : MpR n α)
theorem realHeight_pos (g : Sp n ℝ) : 0 < RealIwasawaHeight g := by
  obtain ⟨a, b, k, hk, rfl⟩ := real_iwasawa_decomposition g
  rw [realHeight_iwasawa_eq_abs_det a b hk]; exact abs_pos.2 a.det_ne_zero
end re
end SymplecticTransfer.AdelicThetaCover
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
noncomputable section
namespace SymplecticTransfer.AdelicThetaCover
open AdelicSymplecticBasics GlobalWeilRepresentation
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
  {ψ : GlobalAddCharacter F S0} {C : SemilocalMetaplecticCovers ψ n} {M : Mps ψ n}
def IntD (D : ℕ) : Set (Fin n → F) := {r | ∀ i v, ‖toV v (D * r i)‖ ≤ 1}
def ScaledRealEmbedding (D : ℕ) (r : Fin n → F) : InfinitePlace F × Fin n → ℝ := fun p => re p.1 (D * r p.2)
def uD (k D : ℕ) : (Fin n → F) → ℝ := (IntD D).indicator fun r => ((1 + ‖ScaledRealEmbedding D r‖) ^ k)⁻¹
variable (ΦR : C.S) {Φ : ∀ v : Pf F S0, SchwartzBruhatSpace n v.1}
def hR (g : GA F S0 n) : ℝ := ∏ w, matrixEntrySupNorm (g.1.1 w).val
variable [NeZero n]
end SymplecticTransfer.AdelicThetaCover
end
end
