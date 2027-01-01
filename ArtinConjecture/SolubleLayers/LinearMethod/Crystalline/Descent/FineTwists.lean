import ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.LocalHolomorphy
import ArtinConjecture.SolubleLayers.LinearMethod.ArtinMap
import ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Defs
import ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Statement
import ArtinConjecture.SolubleLayers.SelmerGroups.Duality.PoitouTate
import ArtinConjecture.SolubleLayers.SelmerGroups.Lines.DeepPrimes
import ArtinConjecture.SolubleLayers.SelmerGroups.Bundles.Basic
import ArtinConjecture.SolubleLayers.LinearMethod.WeightLemmas
import ArtinConjecture.SolubleLayers.LinearMethod.LocalClassFieldTheory
import ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Shapiro
import ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.Main
open Filter Topology
open scoped Matrix
namespace ArtinSoluble.L.Crys.Desc
variable {p : ℕ} [Fact p.Prime] {C A ν : Type} [NormedField C] [NormedAlgebra ℚ_[p] C] [NormedAlgebra (PadicAlgCl p) C]
  [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [NormedCommRing A] [NormedAlgebra C A] 
  [Fintype ν] [DecidableEq ν] 
  [NormedAlgebra (PadicAlgCl p) A] [IsScalarTower (PadicAlgCl p) C A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A]
  

theorem exists_eps (K : LimitField p) {w : Place p} (h : w.IsFixed) (hw : w ∉ pPlaces p) :
    ∃ g ∈ w.D, g ∈ K ∧ ∃ q : ℕ, 2 ≤ q ∧ (eps p g : ℤ_[p]) * q = 1 := by
  obtain ⟨v, e, -⟩ := h.exists_qPlace
  obtain ⟨φ, hφ⟩ := w.exists_isFrob K
  refine ⟨φ, hφ.mem_D, hφ.mem, v.char ^ w.resDeg K, Nat.one_lt_pow (w.resDeg_pos K).ne' v.char_prime.one_lt, ?_⟩
  have := hφ.eps_mul_norm hw
  rwa [Cheb.norm_eq e tendsto_const_nhds, ← Nat.cast_pow] at this

end ArtinSoluble.L.Crys.Desc
