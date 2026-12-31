import ArtinConjecture.AllFields.Lifts.LiftingRing.TorusMap.DistinctEigenvalues
import ArtinConjecture.AllFields.Lifts.LiftingRing.TorusMap.ProPImage
import ArtinConjecture.AllFields.Monodromy.InitialPointLemmas
import ArtinConjecture.AllFields.RigidSpaces.Etale
noncomputable section
namespace ArtinAllFields.GaloisLifts.LiftingRing.Tor
open ArtinSoluble ArtinSoluble.CA Gal IsLocalRing Function
variable {p n : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {b : Base F} {S₀ S T : F.Lev} {A R R' k k' : Type} [CommRing A] [CommRing R] [CommRing R'] [Field k] [Field k']
open Polynomial (X aeval)
variable {f : 𝒴 n b S →+* R} {v : F.Prime} {g h : F.G} {δ δ' : T.Tor (n + 1) →* Rˣ} {l : Fin (n + 1) → R} {ψ ψ' : F.G → Fin (n + 1) → R}

def val (δ : T.Tor (n + 1) →* Rˣ) (v : F.Prime) (g : F.G) (i : Fin (n + 1)) : R := δ (T.emb i (T.loc v.place g))

variable (f v ψ) in
structure IsLocalCharacterFamily : Prop where
  one : ψ 1 = 1
  mul : ∀ g ∈ Dec v, ∀ h ∈ Dec v, ψ (g * h) = ψ g * ψ h
  wild : Wild v → ∀ g ∈ Dec v, ∀ i, ψ g i = (pt f).δ v i g
  roots : ∀ g ∈ Dec v, ((pt f).mat g).charpoly = ∏ i, (X - .C (ψ g i))

theorem _root_.ArtinAllFields.GaloisLifts.LiftingRing.CharsAt.ch (c : CharsAt (pt f) δ v) : IsLocalCharacterFamily f v (val δ v) :=
  have m g (a : g ∈ Dec v) h (c : h ∈ Dec v) : val δ v (g * h) = val δ v g * val δ v h := funext fun i => by
    simp [val, T.loc_mul (w := v.place) (a := g) (b := h) ⟨a, g.2⟩ ⟨c, h.2⟩]
  ⟨(Pi.isUnit_iff.2 fun _ => Units.isUnit _ : IsUnit (val δ v 1)).mul_eq_left.1 (by rw [← m _ (one_mem _) _ (one_mem _), mul_one]), m, c.1, c.2⟩

namespace IsLocalCharacterFamily
variable (c : IsLocalCharacterFamily f v ψ)
include c

def hom : v.D →* Fin (n + 1) → R := ⟨⟨fun g => ψ ⟨g, g.2.2⟩, c.one⟩, fun g h => c.mul ⟨g, g.2.2⟩ g.2.1 ⟨h, h.2.2⟩ h.2.1⟩

theorem map (j : R →+* R') : IsLocalCharacterFamily (j.comp f) v fun g i => j (ψ g i) :=
  ⟨by ext; simp [c.one], fun g a h b => by ext; simp [c.mul g a h b], fun w g a i => by simp [c.wild w g a, pt_comp],
    fun g a => by simp [mat_comp, Matrix.charpoly_map, c.roots g a, Polynomial.map_prod]⟩

theorem trace (a : g ∈ Dec v) (d : h ∈ Dec v) (m : ℕ) : (mat f g ^ m * mat f h).trace = ∑ j, ψ g j ^ m * ψ h j := by
  rw [← map_pow, ← map_mul, Matrix.trace_eq_neg_charpoly_nextCoeff, mat_apply, c.roots _ (mul_mem (pow_mem a m) d), Polynomial.prod_X_sub_C_nextCoeff, neg_neg,
    c.mul _ (pow_mem a m) _ d, show ψ (g ^ m) = ψ g ^ m from c.hom.map_pow ⟨g, a, g.2⟩ m]; rfl

theorem ext (c' : IsLocalCharacterFamily f v ψ') (a : g ∈ Dec v) (s : Sep (ψ g)) (e : ψ g = ψ' g) (d : h ∈ Dec v) : ψ h = ψ' h := funext fun i =>
  (s.lin (mat f g) i).elim fun _ H => (H _ _ (c.trace a d)).symm.trans (H _ _ (e ▸ c'.trace a d))

end IsLocalCharacterFamily

variable [IsCNL R] [PComplete p R] {χ : Fin (n + 1) → F.G →* Rˣ} (has : ∀ i, T.Has (χ i)) (sm : ∀ i g, (χ i g).1 - 1 ∈ maximalIdeal R)
include has sm
end ArtinAllFields.GaloisLifts.LiftingRing.Tor
