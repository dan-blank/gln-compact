import Reciprocity.FontaineMazur.Local.Parameters.AtEll.Basis
import Reciprocity.FontaineMazur.Local.Parameters.AtEll.Statement

noncomputable section

open PeriodRingTheory Matrix

namespace FontaineMazurTheory.Local.Parameters.AtEll

variable {ℓ j : ℕ} [Fact ℓ.Prime] {g : GalK ℚ_[ℓ]} {n : Type} [Fintype n] [DecidableEq n] {ρ : GalK ℚ_[ℓ] →* Matrix n n (PadicAlgCl ℓ)}

local notation "𝕜" => PadicAlgCl ℓ
local notation "𝔹" => PeriodRing ℓ

theorem col_weilAction (d : n → 𝔹) : replicateCol Unit (weilAction ρ j g d) = up (ρ g) * (replicateCol Unit d).map (weil j g) :=
  Matrix.ext fun _ _ => (LinearMap.sum_apply ..).trans (Finset.sum_congr rfl fun _ _ => Algebra.smul_def (R := 𝕜) (A := 𝔹) ..)

theorem weilAction_eq_self {d : n → 𝔹} : weilAction ρ 0 g d = d ↔ Fixes ρ g (replicateCol Unit d) := by
  rw [Fixes, ← weil_zero, ← col_weilAction, replicateCol_inj]

namespace PeriodBasis

variable (B : PeriodBasis ρ) (v : n → PadicAlgCl ℓ)

def combine : (n → 𝕜) →ₗ[𝕜] n → 𝔹 := B.A.mulVecLin.restrictScalars 𝕜 ∘ₗ (Algebra.linearMap 𝕜 𝔹).compLeft n

theorem col_combine : replicateCol Unit (B.combine v) = B.A * up (replicateCol Unit v) := rfl

theorem combine_injective : Function.Injective B.combine := fun _ _ h =>
  replicateCol_injective (B.cancel (congrArg (replicateCol Unit) h))

theorem weilAction_combine (w : IsWeil j g) : weilAction ρ j g (B.combine v) = B.combine (B.mat j g *ᵥ v) :=
  replicateCol_injective (ι := Unit) (by rw [col_weilAction, col_combine, B.weil_mul_up w]; rfl)

theorem monodromy_combine (k : ℕ) : (monodromy ℓ n ^ k) (B.combine v) = B.combine (B.N ^ k *ᵥ v) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ', Module.End.mul_apply, ih, ← mulVec_mulVec]
    exact replicateCol_injective (ι := Unit) (B.der_mul_up (replicateCol Unit (B.N ^ k *ᵥ v)))

theorem range_combine : LinearMap.range B.combine = AtEll.weilDeligne ρ B.H.toSubgroup (value ℓ) := by
  refine le_antisymm ?_ (Submodule.span_le.2 fun d ⟨fixes, scalar⟩ => ?_)
  · rintro _ ⟨v, rfl⟩
    refine Submodule.subset_span ⟨fun g m => weilAction_eq_self.2 ?_, fun c m => replicateCol_injective (ι := Unit) ?_⟩
    · rw [Fixes, col_combine, map_mul_alg, map_up, ← Matrix.mul_assoc, B.left g m]
    · change c • replicateCol Unit (B.combine v) = value ℓ c • replicateCol Unit (B.combine v)
      rw [col_combine, ← B.smul, Matrix.smul_mul, smul_smul, B.scalar c m, smul_assoc]
  have := scalar B.ε B.mem
  rw [B.value_eq, one_smul] at this
  exact ⟨(B.coords (replicateCol Unit d) · ()), replicateCol_injective (ι := Unit)
    (B.mul_coords (fun g m => weilAction_eq_self.1 (fixes g m)) (congrArg (replicateCol Unit) this))⟩

end PeriodBasis

end FontaineMazurTheory.Local.Parameters.AtEll
