import ArtinConjecture.AllFields.GaloisPoints.FramedLifting.LocallyConstantCochains
import ArtinConjecture.AllFields.GaloisPoints.LocalGenerators
import ArtinConjecture.AllFields.GaloisPoints.TriangularAlgebra
noncomputable section
namespace ArtinAllFields.Gal.Framed
open ArtinSoluble Polynomial Filter
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {R : Type} [CommRing R]
  (S T : F.Lev) (ρ : F.G → Mat n R)

structure IsHochschildObstruction (f : F.G → F.G → Mat n R) (u : S.primes → F.G → Mat n R) (e : ↥(T.primes \ S.primes) → Mat n R) : Prop where
  sm : Sm₂ T.set f
  auxiliary_property₂ : ∀ v, IsLocallyConstantOfLevel T.set (u v)
  mul : ∀ g h l, f (g * h) l + f g h * ρ l = ρ g * f h l + f g (h * l)
  frame : ∀ v : S.primes, ∀ g ∈ Dec v.1, ∀ h ∈ Dec v.1, f g h = ρ g * u v h - u v (g * h) + u v g * ρ h
  chart : ∀ w : ↥(T.primes \ S.primes), f (tau w.1) (frob w.1) - f (frob w.1) (tau w.1) = e w * ρ (frob w.1) - ρ (frob w.1) * e w

def Killed (t : ℕ) (f : F.G → F.G → Mat n R) (u : S.primes → F.G → Mat n R) (e : ↥(T.primes \ S.primes) → Mat n R) : Prop :=
  ∃ k : F.G → Mat n R, IsLocallyConstantOfLevel T.set k ∧ (∀ g h, t • f g h = ρ g * k h - k (g * h) + k g * ρ h) ∧
    (∀ v : S.primes, ∃ m, ∀ g ∈ Dec v.1, t • u v g = k g + (ρ g * m - m * ρ g)) ∧
    ∀ w : ↥(T.primes \ S.primes), ∃ η : Fin (n + 1) → R, t • e w = k (tau w.1) + ∑ a, η a • (ρ (frob w.1) - 1) ^ a.1

def Solv (t : ℕ) : Prop := ∀ f u e, IsHochschildObstruction S T ρ f u e → Killed S T ρ t f u e

variable {S T ρ} {t : ℕ}

theorem Killed.sum {f : ℕ → F.G → F.G → Mat n R} {u : ℕ → S.primes → F.G → Mat n R} {e : ℕ → ↥(T.primes \ S.primes) → Mat n R}
    (h : ∀ d : ℕ, Killed S T ρ t (f d) (u d) (e d)) (D : ℕ) :
    Killed S T ρ t (∑ d ∈ .range D, f d) (∑ d ∈ .range D, u d) (∑ d ∈ .range D, e d) := by
  induction D with
  | zero => exact ⟨0, .const 0, by simp, fun _ => ⟨0, by simp⟩, fun _ => ⟨0, by simp⟩⟩
  | succ D ih =>
    obtain ⟨k, s, h1, h2, h3⟩ := ih
    obtain ⟨k', s', h1', h2', h3'⟩ := h D
    simp only [Finset.sum_range_succ]
    refine ⟨k + k', s.comp₂ s' (· + ·), fun g h => ?_, fun v => ?_, fun w => ?_⟩
    · simp only [Pi.add_apply, smul_add, h1, h1', mul_add, add_mul]; abel
    · obtain ⟨m, a⟩ := h2 v; obtain ⟨m', b⟩ := h2' v
      exact ⟨m + m', fun g hg => by simp only [Pi.add_apply, smul_add, a g hg, b g hg, mul_add, add_mul]; abel⟩
    · obtain ⟨m, a⟩ := h3 w; obtain ⟨m', b⟩ := h3' w
      exact ⟨m + m', by simp only [Pi.add_apply, smul_add, a, b, add_smul, Finset.sum_add_distrib]; abel⟩

end ArtinAllFields.Gal.Framed
