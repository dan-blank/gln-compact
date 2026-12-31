import GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.RelativeFreeModules
import GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.MatrixBound

noncomputable section

namespace FormsAsCovers.Summit.Far.Halves.Loom

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Set Diagonal.Seeds Model
open MulOpposite (op)

variable {P Ψ ι J : Type} [Divisors P] {d : ℕ} {X : Model P d} (S : Loom X) [OpField Ψ] [Fintype ι] [Fintype J]

local notation "𝚽" => UltraPower X.F tripleUltrafilter

def Spans (j : 𝚽 →ₒ Ψ) (v : ι → J → S.U) (c : ι → Ψ) (r : ENNReal) : Prop := ∀ ⦃n : ℕ⦄ (u : Fin n → S.U) (x : ι → Fin n → J → 𝚽),
  (∀ i l, v i l = ∑ k, op (x i k l) • u k) → r ≤ Rk (mat Ψᵐᵒᵖ Ψ (.of fun k l => ∑ i, j (x i k l) * c i)).range ⊥

end FormsAsCovers.Summit.Far.Halves.Loom
