import ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ResidueDiscCovers.StandardCover.Defs
import ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.KatzMeasures.OrdinaryPlaces
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.LubinTateCovers.UnramifiedClosure
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Covers.Fourier
import ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Covers.TateModules
noncomputable section
open Filter Topology Function
set_option linter.unusedSectionVars false
namespace ArtinSoluble.C.Rec.Mx
variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)} [FiniteDimensional ℚ_[p] K]
  {ι κ ν : Type} [Fintype ι] [Nonempty ι] [Fintype κ] [Nonempty κ] [Fintype ν] [Nonempty ν]
  {G : Cover p K ι} {G' : Cover p K κ} {H : Cover p K ν}

def flip (m : Mul G G' H) : Mul G' G H where
  map := m.map.flip
  mor := m.mor.comp (Disc.isMor_snd.prod Disc.isMor_fst)
  q_map τ x y := (m.q_map τ y x).trans (mul_comm _ _)
  size_map := m.size_map.imp fun _ h => ⟨h.1, fun x y => by rw [mul_comm (G'.size x)]; exact h.2 y x⟩

variable {U : Unif p K} {N : ℕ} (T : Tower U (N + 1))

end ArtinSoluble.C.Rec.Mx
