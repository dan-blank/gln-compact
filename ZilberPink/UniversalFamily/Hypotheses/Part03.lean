import ZilberPink.UniversalFamily.Hypotheses.Part01
import ZilberPink.Siegel.PointCounting.Statement

set_option autoImplicit false
noncomputable section
namespace HypothesesPart1
open Matrix Complex SiegelZilberPink Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

def Over {σ : Type} (K : Subfield ℂ) (P : MvPolynomial σ ℂ) : Prop := ∀ m, P.coeff m ∈ K
def d0 (r n : ℕ) : Matrix (Fin r) (Fin (r + n)) ℚ := Matrix.of fun i j => if Fin.castAdd n i = j then 1 else 0
def emb {n : ℕ} (T : Pt (g + r)) (w : Fin n → ℂ) : Pt (g + (r + n)) :=
  pull (d0 r n) T + corner g (diagonal (Fin.addCases (fun _ => 0) w))
end HypothesesPart1
