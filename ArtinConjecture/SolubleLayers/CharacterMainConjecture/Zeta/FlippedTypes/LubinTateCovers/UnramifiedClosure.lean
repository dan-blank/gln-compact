import ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.FlipDefs
import ForMathlib.Compatibility.MemLp
import ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Adele
noncomputable section
namespace ArtinSoluble.C.Zeta.Flip.LubinTateCoverComparison.Fld
open Filter Topology Function Z.K NumberField Set Polynomial
variable {p : ℕ} [hp : Fact p.Prime] {k : Type} [Field k] [NumberField k] {ι : ℂ →+* ℂ_[p]} {σ : k →+* ℂ} {w : Z.K.Pl k}

variable {K : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  {C₀ : Type} [NormedField C₀] [NormedAlgebra (PadicAlgCl p) C₀] {B : P.Boundary p C₀} {Y : CMTypeData k p} {f g : ℕ} (T : FlipDat Y B f)

variable (K g) in
structure Cyc where
  pb : PowerBasis ℚ_[p] K
  root : IsPrimitiveRoot pb.gen (p ^ g - 1)
  e : ℕ → K →ₐ[ℚ_[p]] ℂ_[p]
  norm : ∀ x, ‖e 0 x‖ = ‖x‖
  gen : ∀ n, e n pb.gen = e 0 pb.gen ^ p ^ n
  succ : ∀ n x, T.c (e (n + 1) x) = B.ς (T.c (e n x))
  eq_iff : ∀ n m, e n = e m ↔ n ≡ m [MOD g]

variable {T} (U : Cyc K g T)

end ArtinSoluble.C.Zeta.Flip.LubinTateCoverComparison.Fld
