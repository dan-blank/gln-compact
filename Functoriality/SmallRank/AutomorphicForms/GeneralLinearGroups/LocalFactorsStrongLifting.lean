import Functoriality.SmallRank.AutomorphicForms.GeneralLinearGroups.LocalStatements
import Functoriality.SmallRank.AutomorphicForms.GeneralLinearGroups.RankinSelberg
import Functoriality.SmallRank.PadicGroups.LocalLanglands.GaloisTransport
import Functoriality.SmallRank.GaloisRepresentations.Basics.SatakeClasses
import Functoriality.SmallRank.LFunctions.AutomorphicLFunctions.AlgebraicProperties
open NumberField Matrix Filter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepresentationsGL
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo)
open WeilDeligneTheory SymmetricPowerDeduction.Loc Lc CharactersWithLocalConditions AutomorphyLiftingStatement
open Red (th good_dual₂)
theorem gk' (W : WeilGroupTheorems) (H : LocalLanglandsExistsPerField) : GK := fun x n ρ ρ' h e => by
  obtain ⟨r, R⟩ := H x
  obtain ⟨σ, g, d⟩ := Red.exists_dual h
  exact Red.dual_iso (Red.dual_iso d (R.inj _ (th ρ) _ (good_reidx _ (good_dual₂ h)) g
    ((Ld.r_th R W h).trans (R.dual _ _ _ h g d).symm))) e
theorem Lt.small (W : WeilGroupTheorems) (P : LocalGLRepresentationTheorems) (B : T.LocalComponentsAdmissible) (M : BoundTowardsRamanujanFinitePlaces) (x : Pt) {n : ℕ} (hn : 0 < n)
    {π : Cusp x.k (Fin n)} (u : π.Unitary) : SymmetricPowerDeduction.Loc.Small (π.par x) := fun a ha => by
  obtain ⟨𝔣, s, o, q, b⟩ := M _ n π x.v hn u
  rw [Cusp.par, lang W P 𝔣 _ _ (by simpa using o) (B _ n π x.v).1.1 q, Multiset.mem_sum] at ha
  obtain ⟨i, -, ha⟩ := ha
  obtain ⟨c, hc⟩ := sq_tw W P (𝔣.δ i) (ne_B _ i) (s i)
  rw [hc, Multiset.mem_singleton] at ha
  have : (0 : ℝ) < 1 / ((n : ℝ) ^ 2 + 1) := by positivity
  rw [ha]; simp only [Complex.ofReal_re]; linarith [b i]
end AutomorphicRepresentationsGL
