module
public import AbcConjecture.NumberFields.SharpDiscriminant.Statements.RationalSystems

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.SharpDiscriminant.RationalSystems
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.SharpDiscriminant.Rat

def invClear {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] (n : ℕ) (D : WittVector p S) : WittVector p S :=
  ∑ k ∈ Finset.range n, (-1) ^ k * WittVector.teichmuller p (D.coeff 0) ^ (n - 1 - k) *
    (D - WittVector.teichmuller p (D.coeff 0)) ^ k

def levelWeight (p : ℕ) {ι : Type} {dep : ι → ℕ} (I : Mon dep) : ℕ := Finsupp.weight (fun v : Var dep => p ^ v.1.2) I

def atMost (p : ℕ) [Fact p.Prime] {ι : Type} [Finite ι] (dep : ι → ℕ) (b : ℝ) : Finset (Mon dep) :=
  (finite_deg_le (p := p) (dep := dep) b).toFinset

def lowSet (p : ℕ) [Fact p.Prime] {ι : Type} [Finite ι] (dep : ι → ℕ) (t : ℝ) : Finset (Mon dep) :=
  (atMost p dep t).filter fun I => deg p 1 I < t

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)

def clearDen {ζ : Type} (k : ℕ) (R : Jet K n ζ) : Jet K n (Option ζ) :=
  ∑ a ∈ R.support, R.coeff a • ((uni p (fun _ : Option ζ => n) K none).coeff 0 ^ (n * (p ^ (n - 1) * k - levelWeight p a)) *
    ev K _ (fun w => uni p (fun _ : Option ζ => n) K (some w) * invClear n (uni p (fun _ : Option ζ => n) K none))
      (monomial a 1))

end

end AbcNumberFields.SharpDiscriminant.RationalSystems
