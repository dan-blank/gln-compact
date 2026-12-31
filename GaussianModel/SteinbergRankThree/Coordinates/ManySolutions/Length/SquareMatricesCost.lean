import GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.Length.Operators
import GaussianModel.SteinbergRankThree.Adic.Lattice.Bounded

noncomputable section

namespace SteinbergRankThree.Coordinates.Many.Length
open Filter Topology GaussianFoundations Maass RankTwoForms ValuedField Half Half.Coef Matrix
open Fintype (card)
open Maass.Adic (incl)
open scoped Kronecker

attribute [-instance] NumberField.IsCMField.starRing

variable {σ : Scale} {ι κ : σ → Type} [∀ i, Fintype (ι i)] [∀ i, Fintype (κ i)]

variable (ι) in
structure IsSpace : Prop where
  poly : σ.Poly fun i => card (ι i)
  nonempty : ∀ᶠ i in σ.𝒰, Nonempty (ι i)

theorem IsSpace.prod (h : IsSpace ι) (k : IsSpace κ) : IsSpace fun i => ι i × κ i :=
  ⟨by simpa using h.poly.mul k.poly, by simpa using And.intro h.nonempty k.nonempty⟩

theorem IsSpace.sum (h : IsSpace ι) (k : IsSpace κ) : IsSpace fun i => ι i ⊕ κ i :=
  ⟨by simpa using h.poly.add k.poly, h.nonempty.mono fun _ _ => inferInstance⟩

variable [Datum] {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {α : Type} [Finite α] (Y : α → K.Sub Unit) {𝕜 : Coef} {R : Chart ι}
  {c c₁ c₂ : α → ∀ i, Matrix (ι i) (ι i) Cl} {p t : ℝ}

open Classical in
def cost (c : α → ∀ i, Matrix (ι i) (ι i) Cl) : ℝ :=
  if h : ∃ R : Chart ι, ordMap K R (fun _ => 1) = 1 ∧ ∀ a, On (↑R.sites)ᶜ (Y a) then opLen Y fun a => ordOp K h.choose (c a) else 0

end SteinbergRankThree.Coordinates.Many.Length
