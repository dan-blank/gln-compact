import GaussianModel.FormsAsCovers.Boundary.Whittaker.AdelicMeasure

set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Boundary
open Filter Topology Grand Grand.Limit Grand.Cusp Matrix GaussianFoundations.Ideles RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Boundary.Whittaker
variable {P ι : Type} {n j A : ℕ} [HasField n] [Divisors P] {S : Support P n} {early late : ι → Test (Fin n) ℝ →ₗ[ℝ] P → ℝ} {E : Type*} [Values E] {t : AdelicVector n}
  {e : j + 1 = frank n} {𝓕 : Filter ι} {W F : GA (frank n) (Fld n) → ℝ} {f : GA (frank n) (Fld n) → ℂ} {r ε : ℝ} {C : E}

structure IsLow (r : ℝ) (A : ℕ) (ε : ℝ) (F : GA (frank n) (Fld n) → ℝ) : Prop where
  continuous : Continuous F
  left (γ g) : F (RamanujanBound.Cusp.global γ * g) = F g
  det (g) : F g ≠ 0 → |detPos g| ≤ r
  le (g) : height g ^ A * |F g| ≤ ε

variable (h : ∀ᶠ i in 𝓕, Horocycle S (early i) (late i) t) (nz : t ≠ 0)
  (good : ∀ K, IsCompact K → ∀ᶠ i in 𝓕, ∀ g ∈ K, g.1 *ᵥ t = Pi.single 0 1 → Good (early i) (late i) S j 0 (Fin.tail (rows e g)))
include h nz good

variable (M : ∀ i, Measures S (late i) E) (cusp : IsCusp f) (decays : Cusp.Decays f) (det : ∀ g, f g ≠ 0 → |detPos g| ≤ r)
include cusp decays det

end FormsAsCovers.Boundary
