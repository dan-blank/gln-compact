import ArtinConjecture.SolubleLayers.LinearMethod.PatchedFamilies.PatchedForm
import ArtinConjecture.SolubleLayers.AutomorphicForms.LocalComponents.InducedApproximants
import ArtinConjecture.GaloisFields.Statements.HidaSlices.SliceTheorem
namespace ArtinSoluble.X.ZV
open Filter NumberField
open ArtinGalois.Fam (Datum Lies SatAt)
open Main.LayerFamilies (pl)

theorem Appr.unr (smo : ArtinGalois.Fam.StrongMultiplicityOneHypothesis) {k : DworkFamily.St.Fld} [NumberField k] {n} {φ : RamanujanSelberg.G k n → ℂ} {π : Z.Form} (h : π.IsUnitaryFormOf φ) {v a} (s : SatAt (pl k v) φ a) : π.Unr v := by
  refine (π.exists_isPar (π.pl v)).imp fun V hV => ⟨hV, ?_⟩
  obtain ⟨pos, cu, odd, sp, wt, inf, rfl⟩ := h
  obtain ⟨ar, ε, r, σ, L, loc, iso⟩ := hV
  exact ((((smo k n φ pos ⟨cu, sp⟩).1 ar ε r L _).2.2 V a ⟨σ, ⟨sp, loc⟩, iso⟩).1 s).1

end ArtinSoluble.X.ZV
