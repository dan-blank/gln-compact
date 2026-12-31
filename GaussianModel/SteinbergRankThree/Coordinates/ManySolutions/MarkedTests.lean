import GaussianModel.SteinbergRankThree.Coordinates.Counts.MarkedConditions
import GaussianModel.SteinbergRankThree.Coordinates.Interpolation.Defs
import GaussianModel.SteinbergRankThree.Adic.Defs

noncomputable section

namespace SteinbergRankThree.Coordinates.Many
open Filter Topology GaussianFoundations Maass Maass.Adic Half Real
open scoped Kronecker

variable [Datum] {σ : Scale} {α ν R : Type} {ι κ : σ → Type}

abbrev Tests (α : Type) (κ ι : σ → Type) (R : Type := Cl) := α → ∀ i, Matrix (κ i) (ι i) R

def AtMost (b : Tests α κ ι) (C : ℝ) : Prop := ∀ᶠ i in σ.𝒰, ∀ a r u, ‖b a i r u‖ ≤ exp (C * σ.N i)

structure Over [∀ i, Fintype (ι i)] (𝕜 : Coef) (b : Tests α κ ι) : Prop where
  poly : σ.Poly fun i => Fintype.card (ι i)
  nonempty : ∀ᶠ i in σ.𝒰, Nonempty (ι i)
  bounded : ∃ C, AtMost b C
  mem : ∀ᶠ i in σ.𝒰, ∀ a r u, b a i r u ∈ 𝕜

def expo [Finite ν] {n : ℕ} (e : ν → Fin n) : ν →₀ ℕ := Finsupp.equivFunOnFinite.symm fun k => e k

variable [CommRing R] [Algebra ℚ_[ℓ] R]

def monic (z : Fin 3 → R) (m : ℕ) (a : Matrix (Fin 3) (Fin 3) ℚ_[ℓ]) (k : Fin 3 → ℕ) : Pol R :=
  ∏ j, ∏ t ∈ Finset.range (k j), (.X j + .C (∑ l, (a j - node m t) l • z l))

def denominatorInv (z : Fin 3 → Cl) (m : ℕ) (k : Fin 3 → ℕ) : Cl := ∏ j, ∏ t ∈ Finset.range (k j), (dot z (node m (k j) - node m t))⁻¹

abbrev Rows (σ : Scale) (_ : σ) : Type := D × (Fin 3 →₀ ℕ)

open Classical in
def jetTestFamily (z : Fin 3 → R) (m : σ → ℕ) (w : ℝ) (u : ∀ i, Idx m w i → R) (A : α → Addr → ℝ) : Tests α (Rows σ) (Idx m w) R :=
  fun a i => .of fun r k => if r ∈ jetsOf (m i) (σ.N i) (A a) then u i k * (monic z (m i) (matL r.1) fun j => k j).coeff r.2 else 0

def point (z : Fin 3 → Cl) (m : σ → ℕ) (w : ℝ) (A : α → Addr → ℝ) : Tests α (Rows σ) (Idx m w) :=
  jetTestFamily z m w (fun i k => denominatorInv z (m i) fun j => k j) A

def moving [Fintype ν] (z : Fin 3 → Cl) (v : ν → Fin 3 → Cl) (l : Fin 3) : MvPolynomial ν Cl := .C (z l) + ∑ k, .C (v k l) * .X k

end SteinbergRankThree.Coordinates.Many
