import AbcConjecture.NumberFields.CurveHeightBound.Lemmas.IrreducibilityStatements

noncomputable section
namespace AbcNumberFields.D
open Polynomial NumberField

variable {F : Type} [Field F] [NumberField F]

private theorem house_coe_add_le' (x y : 𝓞 F) : house ((x + y : 𝓞 F) : F) ≤ house (x : F) + house (y : F) := by
  rw [show ((x + y : 𝓞 F) : F) = (x : F) + (y : F) from map_add (algebraMap (𝓞 F) F) x y]
  unfold house
  rw [map_add]
  exact norm_add_le _ _

private theorem house_coe_neg' (x : 𝓞 F) : house ((-x : 𝓞 F) : F) = house (x : F) := by
  rw [show ((-x : 𝓞 F) : F) = -(x : F) from map_neg (algebraMap (𝓞 F) F) x]
  unfold house
  rw [map_neg, norm_neg]

def CoeffBound (P : (𝓞 F)[X][X]) (B : ℝ) : Prop := ∀ e : ℕ × ℕ, house ((coeffAt P e : 𝓞 F) : F) ≤ B

theorem CoeffBound.add {P Q : (𝓞 F)[X][X]} {B C : ℝ} (hP : CoeffBound P B) (hQ : CoeffBound Q C) :
    CoeffBound (P + Q) (B + C) := fun e => by
  unfold coeffAt
  rw [Polynomial.coeff_add, Polynomial.coeff_add]
  exact (house_coe_add_le' _ _).trans (add_le_add (hP e) (hQ e))

theorem CoeffBound.neg {P : (𝓞 F)[X][X]} {B : ℝ} (hP : CoeffBound P B) : CoeffBound (-P) B := fun e => by
  unfold coeffAt
  rw [Polynomial.coeff_neg, Polynomial.coeff_neg, house_coe_neg']
  exact hP e

theorem CoeffBound.sub {P Q : (𝓞 F)[X][X]} {B C : ℝ} (hP : CoeffBound P B) (hQ : CoeffBound Q C) :
    CoeffBound (P - Q) (B + C) := by
  rw [sub_eq_add_neg]
  exact hP.add hQ.neg

end AbcNumberFields.D
