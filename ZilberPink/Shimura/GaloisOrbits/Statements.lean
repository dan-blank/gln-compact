import ZilberPink.AbelianType.PoincareSeries.Numerator
import ZilberPink.Shimura.Transport.Iface
import ZilberPink.Siegel.AlgebraicityStatements
import ZilberPink.MumfordTateComplexity.DescentStatements

set_option autoImplicit false
noncomputable section
namespace ShimuraZilberPink.GaloisOrbits
open Matrix Complex MvPolynomial ShimuraZilberPink.LieLatticeDatum
open SiegelZilberPink (Par)
open SiegelZilberPink.F (fm img)
open ShimuraZilberPink.As (Cht)

section
variable {D D' E : LieLatticeDatum} {n n' : ℕ}
structure IsProfiniteAutomorphism (D : LieLatticeDatum) (u u' : ℕ → SquareMatrix₁₁ D.n ℤ) : Prop where
  coh : ∀ N N', 0 < N' → N ∣ N' → MatrixCongruentMod₂ N (u N) (u N') ∧ MatrixCongruentMod₂ N (u' N) (u' N')
  br : ∀ N, 0 < N → ∀ a, MatrixCongruentMod₂ N (u N * ad D.L ℤ a) (ad D.L ℤ (u N *ᵥ a) * u N) ∧
    MatrixCongruentMod₂ N (u' N * ad D.L ℤ a) (ad D.L ℤ (u' N *ᵥ a) * u' N)
  inv : ∀ N, 0 < N → MatrixCongruentMod₂ N (u' N * u N) 1 ∧ MatrixCongruentMod₂ N (u N * u' N) 1
variable (e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n)
end

def K : Prop := ∀ (D : LieLatticeDatum) u u', IsProfiniteAutomorphism D u u' → ∀ U U', Carry u U U' → Module.finrank ℚ U ≤ Module.finrank ℚ U' ∧
  (∀ V V', Carry u V V' → Carry u (U ⊓ V) (U' ⊓ V') ∧ Carry u (U ⊔ V) (U' ⊔ V')) ∧ Carry u (D.der U) (D.der U') ∧
  Carry u' (D.cen U') (D.cen U) ∧ (Module.finrank ℚ U' ≤ Module.finrank ℚ U → Carry u' U' U ∧
    ∀ N v N', D.IsProj U N v → D.Den U' N' → ∃ v', D.IsProj U' N v' ∧ ∀ M, 0 < M → MatrixCongruentMod₂ M (u M * v) (v' * u M))
def Spn {n : ℕ} (U : RationalSubspace₃ n) (X : ℕ) : Prop := U ≤ Submodule.span ℚ {x ∈ U | ∃ a, x = cz a ∧ ∀ i, |a i| ≤ X}
def lieTransporter (D : LieLatticeDatum) (U V : RationalSubspace₃ D.n) : RationalSubspace₃ D.n := ⨅ x ∈ U, V.comap (ad D.L ℚ x).mulVecLin
def RationalSubspaceSizeBound : Prop := ∀ D : LieLatticeDatum, ∃ c : ℕ, ∀ U X, Spn U X → (∀ y, D.Nor U y → ∃ N ≤ (X + 2) ^ c, D.Den U N) ∧
  ∀ V, Spn V X → Spn (U ⊓ V) ((X + 2) ^ c) ∧ Spn (lieTransporter D U V) ((X + 2) ^ c)
end ShimuraZilberPink.GaloisOrbits
