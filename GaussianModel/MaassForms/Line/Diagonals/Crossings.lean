import GaussianModel.MaassForms.Line.Diagonals.LineIsCurve

namespace Maass.Line.Diagonals
open GaussianFoundations Adic Adelic Filter Topology Polynomial Quadratic Matrix
variable {ℓ : ℕ} [Fact ℓ.Prime] {σ : Scale} {r : σ → ℤ} {E : Type} [NontriviallyNormedField E] [IsUltrametricDist E] [CharZero E] {F : Quadratic ℓ E}
  {k : Lin} [Tensor k] [Complete k] {𝒜 : Adic σ E k} {T T' X : Frame k (Shift ℓ) (Plane ℓ)} {f : F.Circle} {φ φ' : Profile (Shift ℓ)}

theorem HasMass.outer (t : Tendsto r σ.𝒰 atTop) (e : ℕ) (S : Div ℓ) :
    HasMass ℓ r (fun i => (Line.orders (r i + e) (σ.N i) S).degree) (ℓ ^ (2 * e : ℤ) * S.mass) :=
  ((tendsto_degree_orders (tendsto_atTop_add_const_right _ (e : ℤ) t) S).const_mul _).congr fun i => by
    have := prime_pos (ℓ := ℓ)
    rw [vol, mul_add, zpow_add₀ this.ne']; field_simp

end Maass.Line.Diagonals
