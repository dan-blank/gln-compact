import GaussianModel.SteinbergRankThree.Line.Diagonals.CurveStructure
import GaussianModel.MaassForms.Line.Diagonals.Crossings

namespace SteinbergRankThree.Line.Diagonals
open GaussianFoundations Maass Maass.Line.Diagonals Adic Filter Topology Polynomial SteinbergRankThree.Line.Embedding
variable {K : Type} [Field K] [NumberField K] {v : Ideles.Place K} {σ : Scale} {r : σ → ℤ} {E : Type} [NontriviallyNormedField E] [IsUltrametricDist E] [CharZero E] {F : Embedding v E}
  {k : Lin} [Tensor k] [Complete k] {𝒜 : Adic σ E k} {T T' X : Frame k (Shift v) (Away v)} {f : F.Circle} {φ φ' : Profile (Shift v)}

theorem HasMass.outer (t : Tendsto r σ.𝒰 atTop) (e : ℕ) (S : Div v) :
    HasMass v r (fun i => (Line.orders (r i + e) (σ.N i) S).degree) (Ideles.pnorm v ^ (e : ℤ) * S.mass) :=
  ((tendsto_degree_orders (tendsto_atTop_add_const_right _ (e : ℤ) t) S).const_mul _).congr fun i => by
    have := Ideles.pnorm_pos v
    rw [vol, zpow_add₀ this.ne']; field_simp

end SteinbergRankThree.Line.Diagonals
