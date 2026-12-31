import ZilberPink.Shimura.GaloisOrbits.Statements
import ZilberPink.Shimura.HermitianDomains.KillingForm
import ZilberPink.Shimura.Finiteness.GroupAction
import ZilberPink.MumfordTateComplexity.RationalMatrixSpaces

set_option autoImplicit false
noncomputable section
namespace ShimuraZilberPink.GaloisOrbits.RationalSubspaceSize
open Matrix ShimuraZilberPink.L ShimuraZilberPink.LieLatticeDatum
open ShimuraZilberPink.SubvarietyGenericStructure (intCast_mulVec₂)
open MumfordTateComplexity (zq)
variable {n : ℕ} {U V W : RationalSubspace₃ n} {X Y : ℕ}

theorem ind (h : Spn U X) (k : ∀ a, cz a ∈ U → (∀ i, |a i| ≤ X) → cz a ∈ W) : U ≤ W :=
  le_trans h (Submodule.span_le.2 (by rintro _ ⟨m, a, rfl, b⟩; exact k a m b))
theorem bd {f g : Fin n → ℤ} {a b : ℕ} (hf : ∀ i, |f i| ≤ a) (hg : ∀ i, |g i| ≤ b) : |∑ i, f i * g i| ≤ (n * (a * b) : ℕ) := by
  have := MumfordTateComplexity.Z.sum_bd (f := f) (g := g) (a := a) (b := b) (fun i => by exact_mod_cast hf i) fun i => by exact_mod_cast hg i
  rw [Fintype.card_fin] at this
  exact_mod_cast this

def Cut (U : RationalSubspace₃ n) (X : ℕ) : Prop := ∃ S : Set (CoordVector n ℤ), (∀ s ∈ S, ∀ i, |s i| ≤ X) ∧ ∀ x, x ∈ U ↔ ∀ s ∈ S, x ⬝ᵥ cz s = 0
variable {D : LieLatticeDatum}
end ShimuraZilberPink.GaloisOrbits.RationalSubspaceSize
