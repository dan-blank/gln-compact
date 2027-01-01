import Functoriality.SmallRank.AutomorphicForms.GeneralLinearGroups.LocalStatements
import Functoriality.SmallRank.AutomorphicForms.GeneralLinearGroups.RankinSelberg
import Functoriality.SmallRank.PadicGroups.LocalLanglands.GaloisTransport
import Functoriality.SmallRank.GaloisRepresentations.Basics.SatakeClasses
import Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.SolubleStatement
import Functoriality.SmallRank.AutomorphicForms.StrongMultiplicityOne.UnitaryReduction
open NumberField Matrix Filter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepresentationsGL
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo)
open WeilDeligneTheory SymmetricPowerDeduction.Loc Lc CharactersWithLocalConditions AutomorphyLiftingStatement
namespace Lt
theorem hecke_sat (W : WeilGroupTheorems) (P : LocalGLRepresentationTheorems) {x : Pt} {n : ℕ} {ρ : Rp (GLv (Fin n) x.v)} (g : ρ.Good) {α}
    (h : HeckeM ρ α) : Unr (rec' x _ ρ) ∧ sat (rec' x _ ρ) = ms α := by
  obtain ⟨s, z, q, e⟩ := h
  have u := (P.cas x _ ρ g).1 s
  refine ⟨u, ?_⟩
  rw [← sup_unr u, supp W P _ _ _ ρ (fun _ => good_triv) g q]
  simp only [rec_nu W P (card_borel _)]
  rw [sup_unr (AutomorphicComparison.unr_sum.2 fun i a ha => Multiset.mem_singleton.1 ha ▸ unramified_unramifiedPoint _)]
  refine (sat_sum z).trans (Multiset.map_congr rfl fun a _ => ?_)
  have : (SymplecticTransfer.qv x.v : ℂ) = x.q := by exact_mod_cast q_eq x
  rw [e, this]
end Lt
open Lt
variable (W : WeilGroupTheorems) (P : LocalGLRepresentationTheorems) (F : FlathTheorem) (B : T.LocalComponentsAdmissible) (M : LocalHarmonicAnalysis.MultiplicityOne₃)
include W P F B M
end AutomorphicRepresentationsGL
