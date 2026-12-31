import Functoriality.SmallRank.Statements.SatoTate.Defs
section
open Filter MeasureTheory Equiv Topology
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
section
variable {n : ℕ}
def Gap (C : ℤ) (β : W n) : Prop := ∀ i j, i ≠ j → C ≤ |β i - β j|
def Orth (A : W n → W n → ℂ) : Prop := ∀ η > (0 : ℝ), ∀ a a' : W n, ∃ C, ∀ β, Gap C β →
  ‖A (β + a) (β + a') - (if a = a' then 1 else 0)‖ ≤ η
end
structure Cx (n : ℕ) (B : Type) where
  Y : Set (W n)
  r : W n → B
  P : B → B →₀ ℤ
  c : B → W n → ℂ
  A : W n → W n → ℂ
  h : IntLaurentPolynomialRing n
  Pp : ∀ a a', 0 ≤ P a a'
  e3 : ∀ β ∈ Y, ∀ ρ, c ρ β = if ρ = r β then 1 else 0
  adj : ∀ β ∈ Y, ∀ ρ, (P (r β) ρ : ℂ) = ∑ i, c ρ (β - er i)
  cA : ∀ β ∈ Y, ∀ β', c (r β) β' = A β β'
  sumCoeffEqShiftSum : ∀ β ∈ Y, ∀ β', ((P (r β)).sum fun ρ m => (m : ℂ) * c ρ β') = ∑ i, A (β - er i) β'
  orth : Orth A
  cl : ∀ η > (0 : ℝ), ∀ F : Finset (W n), ∃ C, ∀ γ, Gap C γ → ∀ ρ, ∑ a ∈ F, ‖c ρ (γ + a)‖ ^ 2 ≤ 1 + η
  f1 : ∃ η > (0 : ℝ), ∃ C, ∀ β ρ, Gap C β → ‖c ρ β - 1‖ ≤ η → β ∈ Y
  int : ∀ ρ β, ∃ z : ℤ, (h.coeff.sum fun w a => (a : ℂ) * c ρ (β - w)) = z
  h0 : h ≠ 0
  l2 : ∃ m : ℕ, MemLp (fun t => ev t (Del n ^ m) / ev t h) 2 (dz n)
section
variable {R B : Type} [CommRing R] {D : Dat R B} {n : ℕ} (g : Gal D n)
def Gal.co (f : IntLaurentPolynomialRing n) (β : W n) : ℂ := fc (fun t => ev t f * g.u t) β
def Gal.J (s : Perm (Fin n)) (γ : W n) : ℂ := fc (fun t => ev t (act s g.h) / ev t g.h) γ
def Gal.Y (e : ℤˣ) : Set (W n) := {β | ∃ ρ, g.k (D.b ρ) = (e : ℤ) • g.Φ β}
end
end SchurFunctorLifts
end
end
section
open Filter Topology
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace UltrafilterChamberSetting

structure BoundaryUltrafilterData (n : ℕ) (B : Type) where
  X : Cx n B
  U : Ultrafilter ℕ
  γ : ℕ → W n
  l : Fin n → ℝ
  hl : ∃ i, 0 < l i
  hg : ∀ C, ∀ᶠ t in (U : Filter ℕ), Gap C (γ t)
  hY : ∀ β : W n, 0 < ∑ i, l i * β i → ∀ᶠ t in (U : Filter ℕ), γ t + β ∈ X.Y
  hn : ∀ᶠ t in (U : Filter ℕ), γ t ∉ X.Y

variable {n : ℕ} {B : Type} (S : BoundaryUltrafilterData n B)

theorem BoundaryUltrafilterData.ne (S : BoundaryUltrafilterData n B) : (Finset.univ : Finset (Fin n)).Nonempty := ⟨S.hl.choose, Finset.mem_univ _⟩
def BoundaryUltrafilterData.lam : ℝ := Finset.univ.sup' S.ne S.l
def BoundaryUltrafilterData.I : Finset (Fin n) := Finset.univ.filter fun i => S.l i = S.lam
def BoundaryUltrafilterData.r : Fin n := (Finset.exists_mem_eq_sup' S.ne S.l).choose
def BoundaryUltrafilterData.Good (a : W n) : Prop := ∀ᶠ t in (S.U : Filter ℕ), S.γ t + a ∈ S.X.Y
def BoundaryUltrafilterData.P (β : W n) (t : ℕ) : B →₀ ℤ := S.X.P (S.X.r (S.γ t + β))
def BoundaryUltrafilterData.IsAdmissibleBasisChoice (t : ℕ) (ρ : B) : Prop :=
  1 ≤ S.P (er S.r) t ρ ∧ ∀ i, S.Good (er S.r - er i) → ρ ≠ S.X.r (S.γ t + (er S.r - er i))
def BoundaryUltrafilterData.ρ (t : ℕ) : B := @Classical.epsilon B ⟨S.X.r 0⟩ (S.IsAdmissibleBasisChoice t)
def BoundaryUltrafilterData.v (a : W n) : ℂ := lim (Filter.map (fun t => S.X.c (S.ρ t) (S.γ t + a)) S.U)

end UltrafilterChamberSetting
end SchurFunctorLifts
end
end
section
open Equiv
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace LinearExpansionPositivity
variable {R B : Type} [CommRing R] (D : Dat R B)

def tl : R →ₗ[ℤ] R := D.θ.toAddMonoidHom.toIntLinearMap

@[simp] theorem involutionLinear_apply (x : R) : tl D x = D.θ x := rfl

def cf (c : B) : R →ₗ[ℤ] ℤ := Finsupp.lapply c ∘ₗ D.b.repr.toLinearMap

@[simp] theorem basisCoeff_apply (c : B) (x : R) : cf D c x = D.b.repr x c := rfl

end LinearExpansionPositivity

end SchurFunctorLifts
end
end
