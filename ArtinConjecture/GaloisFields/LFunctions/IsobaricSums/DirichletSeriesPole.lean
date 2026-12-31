import ArtinConjecture.GaloisFields.LFunctions.IsobaricSums.RamakrishnanLemma
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.VirtualIsobaricSum
open Filter IsDedekindDomain NumberField
open scoped Classical

variable {F : Type} [Field F] [NumberField F] {k : ℕ}

def VirtualIsobaricSum₂.Z (D : VirtualIsobaricSum₂ F k) (S : Finset (RamanujanSelberg.Pl F)) (χ : ℕ → ℂ) (s : ℝ) : ℂ :=
  ∑' x : RamanujanSelberg.Pl F × ℕ, if x.1 ∈ S then 0 else
    ((‖D.a x.1 (x.2 + 1)‖ ^ 2 : ℝ) : ℂ) * χ (Ideal.absNorm x.1.asIdeal ^ (x.2 + 1)) /
      (((x.2 + 1 : ℕ) : ℂ) * (((Ideal.absNorm x.1.asIdeal : ℝ) ^ (((x.2 + 1 : ℕ) : ℝ) * s) : ℝ) : ℂ))

def VirtualIsobaricSum₂.Top (D : VirtualIsobaricSum₂ F k) (y : ℝ) (d : ℕ) : Prop :=
  (∃ i, D.y i = y) ∧ (∀ i, D.y i ≤ y) ∧ (d : ℤ) = ∑ i with D.y i = y, D.n i ^ 2

end ArtinGalois.VirtualIsobaricSum
