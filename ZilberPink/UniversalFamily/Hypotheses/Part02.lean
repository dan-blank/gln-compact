import ZilberPink.UniversalFamily.Words
import ZilberPink.Siegel.SizeStatements

set_option autoImplicit false
noncomputable section
namespace HypothesesPart1
open Matrix Complex SiegelZilberPink Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

abbrev Vr (g r : ℕ) (R : Type) := Matrix (SymplecticIndex g) (Fin r) R
abbrev Sq (r : ℕ) (R : Type) := Matrix (Fin r) (Fin r) R
def e3 (g r : ℕ) : SymplecticIndex g ⊕ (Fin r ⊕ Fin r) ≃ SymplecticIndex (g + r) :=
  (Equiv.sumSumSumComm _ _ _ _).trans (finSumFinEquiv.sumCongr finSumFinEquiv)
section
variable {R : Type} [Field R]
def blk (a : Mat g R) (v : Vr g r R) (v' : Matrix (Fin r) (SymplecticIndex g) R) (S c d : Sq r R) : Mat (g + r) R :=
  reindex (e3 g r) (e3 g r) (fromBlocks a (fromCols 0 v) (fromRows v' 0) (fromBlocks c S 0 d))
def el (c : R) (a : Mat g R) (v : Vr g r R) (S : Sq r R) : Mat (g + r) R :=
  blk a v (-(vᵀ * J (Fin g) R)) S (-c • 1) (c • 1)
def grp (γ : Mat g R) (b : Vr g r R) (c : Sq r R) : Mat (g + r) R :=
  blk γ b (-(bᵀ * J (Fin g) R * γ)) (c - (2 : R)⁻¹ • (bᵀ * J (Fin g) R * b)) 1 1
end
def rc {m n : Type} (A : Matrix m n ℝ) : Matrix m n ℂ := A.map ofReal
def qr {m n : Type} (A : Matrix m n ℚ) : Matrix m n ℝ := A.map (Rat.cast : ℚ → ℝ)
def pt (τ : Pt g) (v : Vr g r ℝ) (s : Pt r) : Pt (g + r) :=
  reindex finSumFinEquiv finSumFinEquiv (fromBlocks τ (omL τ * rc v) (omL τ * rc v)ᵀ
    (s - (2 : ℂ)⁻¹ • ((rc v.toRows₂)ᵀ * (omL τ * rc v) + (omL τ * rc v)ᵀ * rc v.toRows₂)))
def zz (T : Pt (g + r)) : Matrix (Fin g) (Fin r) ℂ := T.submatrix (Fin.castAdd r) (Fin.natAdd g)
def vv (T : Pt (g + r)) : Vr g r ℝ :=
  fromRows ((zz T).map re - (tau T).map re * (((tau T).map im)⁻¹ * (zz T).map im))
    (-(((tau T).map im)⁻¹ * (zz T).map im))
def ss (T : Pt (g + r)) : Pt r := T.submatrix (Fin.natAdd g) (Fin.natAdd g) +
  (2 : ℂ)⁻¹ • ((rc (vv T).toRows₂)ᵀ * zz T + (zz T)ᵀ * rc (vv T).toRows₂)
def mk (ε : Bool) (𝔥 : Lie g) (B : Submodule ℚ (Vr g r ℚ)) (L : Sub r) : Lie (g + r) :=
  LieSubalgebra.lieSpan ℚ _ {A | ∃ c, (ε = false → c = 0) ∧ ∃ a ∈ 𝔥, ∃ v ∈ B, ∃ S ∈ L, A = el c a v S}
def Spn {m n : Type} (U : Submodule ℚ (Matrix m n ℚ)) (N : ℕ) : Prop :=
  U ≤ Submodule.span ℚ {A ∈ U | ∃ B : Matrix m n ℤ, (∀ i j, |B i j| ≤ N) ∧ B.map (Int.cast : ℤ → ℚ) = A}
def pull {r' : ℕ} (D : Matrix (Fin r) (Fin r') ℚ) (T : Pt (g + r)) : Pt (g + r') :=
  pt (tau T) (vv T * qr D) ((rc (qr D))ᵀ * ss T * rc (qr D))
def pl {r' : ℕ} (D : Matrix (Fin r) (Fin r') ℚ) (𝔩 : Lie (g + r)) : Lie (g + r') :=
  LieSubalgebra.lieSpan ℚ _ {A | ∃ c a v S, el c a v S ∈ 𝔩 ∧ A = el c a (v * D) (Dᵀ * S * D)}

end HypothesesPart1
