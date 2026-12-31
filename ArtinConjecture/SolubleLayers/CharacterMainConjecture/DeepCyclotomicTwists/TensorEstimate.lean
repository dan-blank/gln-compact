import ArtinConjecture.SolubleLayers.CharacterMainConjecture.DeepCyclotomicTwists.Descent
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.DeepCyclotomicTwists.UnramifiedOrbitMaps
noncomputable section
namespace ArtinSoluble.C.Deep
open Filter Topology IsUltrametricDist PadicHodge.G P.DeRhamPeriods₂
open PadicHodge hiding io
open scoped Nat
variable {p : ℕ} [hp : Fact p.Prime] {t : BdRPlus p} {r r' : ℝ} {m : ℕ} {γ : Γ p}
open PhiModuleTheory.T.CyclotomicGenerator (IsTowerGenerator)
attribute [local irreducible] Bd

def tensorSum₂ {Q : Type} [Fintype Q] (e : Q → Qp p) (k : Γ p) : (Q → BdRPlus p) →+ BdRPlus p :=
  .mk' (fun u => ∑ l, fD p (e l) * σDp k (u l)) fun _ _ => by simp only [Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]

attribute [irreducible] tensorSum₂

end ArtinSoluble.C.Deep
