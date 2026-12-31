import AbelianVarieties.MumfordTate.TateForms.Statements.PuncturedPlane.Statement

open Matrix Topology Filter Complex
open scoped Kronecker
noncomputable section
namespace MumfordTateTateForms.Q
open MumfordTateTateForms.V (UniversalCover₂)
variable {S : Finset ℂ} {x : Pl S} {K : IntermediateField ℚ ℂ} {n : ℕ}

open Classical in
def tay (F : UniversalCover₂ x → ℂ) : PowerSeries ℂ :=
  if h : Hol F then .mk fun j => iteratedDeriv j (h (o x)).choose x.1 / j.factorial else 0
def toeplitzJetMatrix {F R : Type} [CommRing R] (m : ℕ) (A : Matrix F F (PowerSeries R)) : Matrix (F × Fin m) (F × Fin m) R :=
  fun p q => if q.2 ≤ p.2 then PowerSeries.coeff (p.2 - q.2 : ℕ) (A p.1 q.1) else 0
def cz {F : Type} (A : Matrix F F ℤ) : Matrix F F ℂ := A.map (↑)

structure Frame (Δ : Cusped K n) (F : Type) [Fintype F] [DecidableEq F] where
  A : UniversalCover₂ Δ.x → Matrix F F ℂ
  A_mod : ∀ a b, Mod fun y => A y a b
  A_unit : ∀ y, IsUnit (A y)
  W : FundamentalGroup (Pl Δ.S) Δ.x →* Matrix F F ℤ
  mon : ∀ g y, A (g • y) = cz (W g) * A y
  ker : ∀ g, Δ.ρ g = 1 → W g = 1
  grow : ∃ T : ℕ, ∀ g a b, |W g a b| ≤ (2 + ∑ i, ∑ k, (|Δ.ρ g i k| + |Δ.ρ g⁻¹ i k|)) ^ T
  e : ℕ
  φ : Matrix F F (PowerSeries ℂ)
  N : Matrix F F ℤ
  φ_eq : ∀ w, 0 < w.im → ∃ v : Matrix F F ℂ, (∀ a b, At (φ a b) (Δ.κ w).1.1 (v a b)) ∧
    A (Δ.κ w) * v = (Δ.κ w).1.1 ^ e • (cz N * A (Δ.κ w))
namespace Frame
variable {Δ : Cusped K n} {F : Type} [Fintype F] [DecidableEq F] (Fr : Frame Δ F)
def Φ (m : ℕ) : Matrix (F × Fin m) (F × Fin m) ℂ := toeplitzJetMatrix m (.of fun a b => tay fun y => Fr.A y a b)
def Θ {m : ℕ} (D : ℕ) (c : ℕ → Matrix (Fin m) (Fin m) ℂ) : Matrix (F × Fin m) (F × Fin m) ℂ :=
  ∑ j ∈ Finset.range D, Fr.φ.map (PowerSeries.coeff j) ⊗ₖ c j
end Frame
end MumfordTateTateForms.Q
