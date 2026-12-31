import Functoriality.SmallRank.PadicGroups.IntertwiningOperators.AdjacentChambers
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped Pointwise NNReal
noncomputable section
namespace SymplecticTransfer.G4
open AdelicSymplecticBasics G1
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}
variable {ψ : AddChar (Fv F v) Circle} {M : Mp n v ψ} {𝔣 : Fam n v} {l l' : 𝔣.Ch} {lam : Fin n → ℤ}
variable (M) in
abbrev PP (lam : Fin n → ℤ) : Subgroup M.G := (parabolicSp v lam).comap M.pr
variable (M) in
def mp (lam : Fin n → ℤ) (x : M.G) : M.G := x * (can M ((pj lam (M.pr x))⁻¹ * M.pr x))⁻¹
variable (M) in
def gam (lam : Fin n → ℤ) (x : M.G) : ℂ := Classical.epsilon fun c => IsGam M (mp M lam x) c
variable (M 𝔣) in
def E (l : 𝔣.Ch) (z : 𝔣.Z) (x : M.G) : Module.End ℂ 𝔣.Y :=
  (gam M (𝔣.up l) x * ch 𝔣 (z + 𝔣.rhoL l) (M.pr x)) • dl 𝔣 (bl 𝔣 (M.pr x))
end SymplecticTransfer.G4
