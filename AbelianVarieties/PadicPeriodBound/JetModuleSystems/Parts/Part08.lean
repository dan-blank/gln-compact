import AbelianVarieties.MumfordTate.TateForms.Algebra.DividedDerivatives.Defs

open MvPolynomial Matrix WittVector Fintype
noncomputable section
namespace MumfordTateTateForms.AW
open MumfordTateTateForms.AS (hd)
variable (q : ℕ) [Fact q.Prime] (w : ℕ) {σ R : Type} [Fintype σ] [DecidableEq σ] [CommRing R]
abbrev Pu (σ R : Type) [CommRing R] := MvPolynomial (σ × Fin w) R
def wt : σ × Fin w → ℕ := fun x => q ^ (x.2 : ℕ)
def UU (R : Type) [CommRing R] (e : σ) : WittVector q (Pu w σ R) := .mk q fun i => if h : i < w then X (e, ⟨i, h⟩) else 0
def tau (c : Matrix σ σ (WittVector q R)) (b : σ → WittVector q R) : Pu w σ R →ₐ[R] Pu w σ R :=
  aeval fun x => (∑ e, .map C (c x.1 e) * UU q w R e + .map C (b x.1)).coeff x.2
def VI (R : Type) [CommRing R] (j : ℕ) : Ideal (WittVector q R) := RingHom.ker (WittVector.truncate j)
def Fil (d : ℕ → AddSubgroup R) : Prop := Monotone d ∧ 1 ∈ d 0 ∧ ∀ i j, ∀ x ∈ d i, ∀ y ∈ d j, x * y ∈ d (i + j)
def FD (d : ℕ → AddSubgroup R) (δ : ℕ) (x : WittVector q R) : Prop := ∀ i < w, x.coeff i ∈ d (δ * q ^ i)
def gam (σ R : Type) [CommRing R] : Pu w σ R →ₐ[R] Pu w σ R := aeval fun x => ghostComponent x.2 (UU q w R x.1)
def aff (g : ℕ → Matrix σ σ R) (a : ℕ → σ → R) : Pu w σ R →ₐ[R] Pu w σ R :=
  aeval fun x => ∑ e, C (g x.2 x.1 e) * X (e, x.2) + C (a x.2 x.1)
def n1 {τ : Type} (N : RingSeminorm R) (p : MvPolynomial τ R) : ℝ := ∑ m ∈ p.support, N (p.coeff m)

def GhostStmt : Prop := ∀ (σ R : Type) [Fintype σ] [DecidableEq σ] [CommRing R],
  (∀ p, weightedTotalDegree (wt q w) (gam q w σ R p) ≤ weightedTotalDegree (wt q w) p) ∧
  ((∀ y : R, q * y = 0 → y = 0) → Function.Injective (gam q w σ R)) ∧
  (∀ (S : Type) [CommRing S] (f : R →+* S) p, MvPolynomial.map f (gam q w σ R p) = gam q w σ S (MvPolynomial.map f p)) ∧
  ∀ m, ∃ p, weightedTotalDegree (wt q w) p ≤ Finsupp.weight (wt q w) m ∧ gam q w σ R p = monomial m ((q : R) ^ Finsupp.weight (wt q w) m) ∧
    ∀ N : RingSeminorm R, N 1 ≤ 1 → n1 N p ≤ q ^ Finsupp.weight (wt q w) m ∧ n1 N (gam q w σ R (monomial m 1)) ≤ q ^ Finsupp.weight (wt q w) m
def a0 (σ R : Type) [CommRing R] : Ideal (Pu w σ R) := Ideal.span (Set.range fun x => X x ^ q ^ (w - 1 - x.2))
def node (t : σ × Fin w → ℕ → ℤ) (d : σ × Fin w → ℕ) (e : σ) : ℤ := ∑ i : Fin w, t (e, i) (d (e, i)) * q ^ (i : ℕ)
def PartsDef42 : Prop := ∀ (ι F : Type) [Fintype ι] [Field F] (k : ℕ) (t : ι → ℕ → F) (g : MvPolynomial ι F), g ≠ 0 →
  (∀ x, ∀ i ≤ k, ∀ j < i, t x i ≠ t x j) →
  k * Nat.card {d : ι → ℕ // ∑ x, d x ≤ k ∧ eval (fun x => t x (d x)) g = 0} ≤ card ι * g.totalDegree * Nat.card {d : ι → ℕ // ∑ x, d x ≤ k}
def TayStmt : Prop := ∀ (A R τ : Type) [CommRing A] [CommRing R] [Fintype τ] (φ : A →+* WittVector q R) (N : Ideal (WittVector q R))
  (g : MvPolynomial τ A) (x y : τ → WittVector q R) (j : ℕ), (q : R) = 0 → (∀ i, x i - y i ∈ VI q R 1 ⊔ N) →
  (∀ α, α.degree < j → eval₂ φ y (hd α g) ∈ VI q R (j - α.degree) ⊔ N) → ∀ β, eval₂ φ x (hd β g) ∈ VI q R (j - β.degree) ⊔ N
end MumfordTateTateForms.AW
