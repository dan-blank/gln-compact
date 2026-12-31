import ArtinConjecture.AllFields.GaloisPoints.LocalGenerators
import ArtinConjecture.AllFields.Monodromy.AmpleMonotone
import ArtinConjecture.AllFields.Lifts.Tori.LocalTorsion
namespace ArtinAllFields.GaloisLifts.EnlargementTwists.Aux
open ArtinSoluble Fld Function BaseChange₃ BaseChange₃.UnitsAndCharacters DiscreteCohomology Dual
variable {p : ℕ} [hp : Fact p.Prime] {E : ImagQuad p} {F : Fld E} {M N : ℕ} [hN : PP p N] {w w' : Place p} {v : F.Prime} {g τ φ : F.G} {x y : F.G → ZMod N}

def Tor (w : Place p) (g : F.G) : Prop := IsOfFinOrder (cl (w.D ⊓ F.G) Set.univ g)

theorem Tor.smul (o : Tor w g) (m : ↑g ∈ w.D) (a : F.G) : Tor (a.1 • w) (a * g * a⁻¹) := by
  have := Cl.conj_cl (g := a.1) (L := w.D ⊓ F.G) (K := (a.1 • w).D ⊓ F.G) (S := .univ) (T := .univ)
    (fun x h => ⟨Place.conj_mem_D_smul.2 h.1, (Place.Aux.conj_iff a.2 x).2 h.2⟩) (fun _ => id) ⟨m, g.2⟩
  exact (congrArg IsOfFinOrder this).mp (MonoidHom.isOfFinOrder _ o)

theorem tor_iff (o : Ov v) (m : ↑g ∈ o.w.D) : Tor o.w g ↔ IsOfFinOrder (o.lc g) := by
  obtain ⟨w, rfl⟩ := o
  change Tor w g ↔ Tor (F.prime w).place (⟨_, F.mover_mem w⟩ * g * ⟨_, F.mover_mem w⟩⁻¹)
  rw [← F.mover_smul]
  exact ⟨fun h => h.smul m ⟨_, F.mover_mem w⟩, fun h => by simpa [mul_assoc] using h.smul (Place.conj_mem_D_smul.2 m) ⟨_, F.mover_mem w⟩⁻¹⟩

variable {J R₀ : Set (Place p)} {S : F.Lev}

end ArtinAllFields.GaloisLifts.EnlargementTwists.Aux
