import AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part01.Lemmas.Part20
import AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionTwo.LemmasPart12.Part06
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Towers.RootsExistence
import AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.BigImage.GaloisTowers.GaloisActionOnCurveGroup

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.S
open Filter Topology Module ProPGrothendieck.AbsoluteGenusZero ProPGrothendieck.AbsoluteGenusZero.N ProPGrothendieck.SenTheoryCharts
open ProPGrothendieck.IR (ContinuousTwistedCocycles continuous_and_cocycle_of_mem_Zc₂)
variable {p : ℕ} [Fact p.Prime]
theorem isCutOutOfCurves_of_subsingleton {Γ M : Type} [Group Γ] [TopologicalSpace Γ] [AddCommGroup M] [Module ℚ_[p] M] [Subsingleton M] (π : Γ →* RingAut (Qb p)) (g : Γ →* End ℚ_[p] M) : IsCutOutOfCurves₂ π g := by
  obtain ⟨X, c, -⟩ := me_holds₃ p
  obtain ⟨a, b, c, d, -⟩ := HyperbolicCurves.isCurve_adjoin_of_transcendental X.dim {c.τ 0} (Set.empty_subset _) (Finset.mem_singleton_self _) c.tr
  exact ⟨X.Ω, _, _, inferInstance, 0, 0, 0, Function.injective_of_subsingleton _, ⟨_, ⟨a, b, c, d, Set.finite_empty⟩, nofun⟩, ⟨∅, .of_forall nofun⟩, fun _ _ _ => ⟨nofun, nofun, nofun⟩⟩
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.S
