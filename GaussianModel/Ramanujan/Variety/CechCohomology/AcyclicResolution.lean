import GaussianModel.Ramanujan.Variety.CechCohomology.GoodDegrees
import GaussianModel.Ramanujan.Variety.CechCohomology.Stalks

noncomputable section
namespace RamanujanBound.Variety.Mod
open CategoryTheory Function
variable {k : Type} [CommRing k] {X : Variety k} {M : X.Mod} {L : ℕ → X.Mod} {g : X.G}

theorem Good.exists_ker {N : X.Mod} (hM : M.Good g) (hN : N.Good g) (f : M ⟶ N) {c : X.H 0 (ker f)} (hc : c ∈ ((ker f).H 0).deg g) :
    ∃ z ∈ (ker f).deg g, X.toH (ker f) z = c := by
  obtain ⟨x, hx, e⟩ := hM.exists ((mapH (M.incl _) 0).map_mem hc)
  have z : f x = 0 := hN.eq_zero (f.map_mem hx) (toH_eq_zero.1 (by rw [← mapH_toH, e]; simp [mapH_mapH, f.hom.comp_ker_subtype]))
  exact ⟨⟨x, z⟩, hx, (ShortExact.sub f.hom.ker).injective (by rwa [mapH_toH])⟩

end RamanujanBound.Variety.Mod
