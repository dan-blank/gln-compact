import ArtinConjecture.SolubleLayers.Main.BoundaryData.InitialFormSlopes
import ArtinConjecture.SolubleLayers.BoundaryPoints.Local.LocalGroups
import ArtinConjecture.SolubleLayers.BoundaryPoints.Torus
import ArtinConjecture.SolubleLayers.FittingIdeals.BasicData
import ArtinConjecture.SolubleLayers.PadicPeriods.SenTheorem
import ArtinConjecture.SolubleLayers.BoundaryPoints.LayersAndTori
import ArtinConjecture.SolubleLayers.FittingIdeals.HeckeFamily.Statement
import ArtinConjecture.SolubleLayers.Main.Defs
import Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilDeligneTwists
noncomputable section
namespace ArtinSoluble.Main.BoundaryDataConstruction
open R.Construct
open FrobeniusInertiaGalois₂ (Fld Gal)
open ArtinGalois.Data (LieOverSamePlace)

theorem exists_weil (K : Fld) [NumberField K] (v : QPlace) {s : GQ} (hI : s ∈ v.I) (hK : s ∈ Gal K) :
    ∃ (w : RamanujanSelberg.Pl K) (i : _) (u : (LocalCorrespondence.lf w).W), ArtinGalois.Fam.Lies v.ideal w ∧ RegularReciprocity.St.Over w i ∧ LocalCorrespondence.LF.deg u = 0 ∧ RegularReciprocity.St.IsWeilGroupImage i u s := by
  let x := WeilDeligneTheory.ptP K inferInstance v.ideal v.isMaximal
  obtain ⟨⟨_, _, _, i, alg, _, θ, eq, deg, _, _⟩, h, hc⟩ := LocalCorrespondence.Fin0.modelExistsAtPoint_holds (LocalCorrespondence.lf x.v) x (.refl _) ⟨fun _ => rfl, rfl⟩
  dsimp only at h; subst h
  dsimp only at hc; subst hc
  obtain ⟨u, hu⟩ := θ.surjective ⟨s, WeilDeligneTheory.localInertiaGroup_le_weilGroup (k := K) (P := v.ideal) ⟨hI, hK⟩⟩
  exact ⟨x.v, i, u, ⟨v.isMaximal, rfl⟩, alg, (deg u).symm.trans (by rw [hu]; exact WeilDeligneTheory.deg_eq_zero_of_mem_localInertiaGroup (k := K) (P := v.ideal) ⟨hI, hK⟩),
    by have := eq u; rwa [hu] at this⟩

theorem exists_isL : ∃ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r := (LocalCorrespondence.local_langlands_of_supercuspidal_correspondence LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal).2.2.1

variable {B : ArtinGalois.Fam.Base} {Δ : Data B} {c : ArtinGalois.Fam.Coef B} {G : Main.Ground Δ c} {Bz : Z.Base B.p} {τ : GQ}

end ArtinSoluble.Main.BoundaryDataConstruction
