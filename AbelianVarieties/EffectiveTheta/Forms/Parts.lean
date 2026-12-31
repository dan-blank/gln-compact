import AbelianVarieties.EffectiveTheta.Variety.PolarisationStatement

namespace ThetaBound

open Matrix AbelianVarietyPoints NumberField CategoryTheory AlgebraicGeometry

abbrev Residues : Type := ∀ N : ℕ+, ZMod N

abbrev Rank (g : ℕ) : Type := Fin g ⊕ Fin g

structure PeriodFrame {K : Fld} (A : AbVar K) (e : Qb →+* ℂ) (g : ℕ) where
  chart : A.X.left.Opens
  parameter : Fin g → Γ(A.X.left, chart)
  exp : (Fin g → ℂ) →+ AdditivePoints₂ A (e.comp (algebraMap K Qb))
  period : Matrix (Fin g) (Rank g) ℂ
  complex : Matrix (Rank g) (Rank g) ℝ
  torsion : (Rank g → ℚ) →+ Geo A
  law : Gal K →* Matrix (Rank g) (Rank g) Residues
  dim_eq : dim A = g
  isExp : IsExp parameter exp
  isPeriod : IsPeriod period complex
  kernel : ∀ z, exp z = 0 ↔ ∃ m : Rank g → ℤ, z = period *ᵥ fun i => (m i : ℂ)
  map_torsion : ∀ q, AdditivePoints₂.map A e rfl (torsion q) = exp (period *ᵥ fun i => (q i : ℂ))
  smul_torsion : ∀ (s : Gal K) (N : ℕ+) (m m' : Rank g → ℤ),
    s • torsion (fun i => m i / N) = torsion (fun i => m' i / N) ↔
      (law s).map (· N) *ᵥ (fun i => (m i : ZMod N)) = fun i => (m' i : ZMod N)

end ThetaBound
