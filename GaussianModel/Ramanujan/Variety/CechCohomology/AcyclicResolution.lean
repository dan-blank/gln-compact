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

structure Resolves (ε : M ⟶ L 0) (d : ∀ i, L i ⟶ L (i + 1)) : Prop where
  d_ε (m : M) : d 0 (ε m) = 0
  d_d (i : ℕ) (x : L i) : d (i + 1) (d i x) = 0
  inj : X.InjOn .univ ε.hom
  exact_zero : X.ExactOn .univ ε.hom (d 0).hom
  exact (i : ℕ) : X.ExactOn .univ (d i).hom (d (i + 1)).hom

namespace Resolves
variable {ε : M ⟶ L 0} {d : ∀ i, L i ⟶ L (i + 1)} (R : Resolves ε d)

theorem short (i : ℕ) : X.ShortExact ((L i).incl (d i).hom.ker).hom (lift (d i) (d (i + 1)).hom.ker (R.d_d i)).hom :=
  .of_on (.of_injective Subtype.val_injective) (.of_exact fun x => ⟨fun h => ⟨⟨x, congrArg Subtype.val h⟩, rfl⟩, fun ⟨y, e⟩ => e ▸ Subtype.ext y.2⟩)
    ((exactOn_iff_surjOn (R.d_d i)).1 (R.exact i))

theorem isoOn : X.IsoOn .univ (lift ε (d 0).hom.ker R.d_ε).hom :=
  .mk (.of_comp (f := ε.hom.codRestrict (d 0).hom.ker R.d_ε) (g := (d 0).hom.ker.subtype) (by convert R.inj; rfl))
    ((exactOn_iff_surjOn R.d_ε).1 R.exact_zero)

def start (j : ℕ) : M.H j ≅ (ker (d 0)).H j := isoOfBijective (mapH (lift ε (d 0).hom.ker R.d_ε) j) (by rw [mapH_hom]; exact mapH_bijective R.isoOn j)

def shift : ∀ i j n : ℕ, j + i = n → ((ker (d i)).H j ⟶ M.H n)
  | 0, j, _, rfl => (R.start j).inv
  | i + 1, j, n, e => (R.short i).delta j ≫ shift i (j + 1) n (by omega)

def cls (i : ℕ) : ker (d i) ⟶ M.H i := toH _ ≫ R.shift i 0 i (zero_add i)

variable (H : ∀ i, (L i).Good g)
include H

end Resolves
end RamanujanBound.Variety.Mod
