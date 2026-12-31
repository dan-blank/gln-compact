import GaussianModel.RankTwo.Square.FunctionField.Basic
import GaussianModel.RankTwo.Square.Kernels.Energy
import GaussianModel.MaassForms.RichFields.AmbientField

noncomputable section
namespace RankTwoForms.Square.Factor
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places Maass Lin.Sub Filter Topology Real

variable {L : Lin} [World L] [Sheaves L] [Places L] {ι κ : Type} [Finite ι] [Finite κ] {Θ : Integers.Theta L} {Q : Square Θ}
  {P : SubField L} {U V X : L.Sub ι} {φ : Posn → ℝ} {m : ℝ} {t : Posn} {H : ℝ} {S : Set Site} (F : Q.Factor)

variable (c : Cancel F.sites ⊥ (F.T m))

def values (φ : Posn → ℝ) (U : L.Sub ι) (t : Posn) : L.Sub ι := c.down (U ⊔ (F.K (shift t φ)).pow ι)

@[gcongr] theorem values_mono (l : U ≤ V) : F.values c φ U t ≤ F.values c φ V t := c.down_mono (sup_le_sup_right l _)

variable {c}

theorem _root_.RankTwoForms.Square.IsFn.down {A : Posn → L.Sub ι} {E' E} {c : Cancel S E' E} (a : Q.IsFn P A) (n : c.In P.toClass) (e : P E')
    (l : Θ.field ≤ P := by field_le) : Q.IsFn P fun t => c.down (A t) :=
  (IsFn.const n.along).relPreimage (a.sup (.const (Class.pow _ e))).left

private theorem off (u : On c.newᶜ U) (φ) : On c.newᶜ (U ⊔ (F.K φ).pow ι) := Class.sup _ u (Class.pow _ (c.off_new (F.on_K φ)))

variable (p : Profile φ) (e : mass φ = m) (l : m ≤ F.width)
include p e l

theorem exc_values_eq_jets_shift (u : On c.newᶜ U) (v : On c.newᶜ V) : exc (F.values c φ U t) (F.values c φ V t) = F.jets (shift t φ) U V := by
  have k : (U ⊔ (F.K (shift t φ)).pow ι) ⊓ (F.T m).pow ι ⊔ (F.K (shift t φ)).pow ι = U ⊔ (F.K (shift t φ)).pow ι := by
    rw [inf_sup_assoc_of_le _ le_sup_right, ← pow_sup, F.T_sup_K (p.shift t) (by simp [e])]; simp
  rw [values, values, c.excess_down (off F u _) (off F v _), ← F.sup_K_jets]
  conv_rhs => rw [← k, sup_K_jets, jets, mass_shift, e]; rhs; rw [← F.rk_T (e ▸ p.mass_nonneg) l]
  simp [mul_div_mul_left, rk_bot]

omit l in
theorem values_off (l : m ≤ F.width) (x : On (F.sites ∪ c.new)ᶜ X) : F.values c φ X t = X := by
  have o : On F.sitesᶜ X := On.mono x (by simp)
  have k : (X ⊔ (F.K (shift t φ)).pow ι) ⊓ (F.T m).pow ι = X ⊓ (F.T m).pow ι := by
    have s := inf_pow_sup (F.indep_T o m) (F.indep_K o (shift t φ))
    rw [F.T_sup_K (p.shift t) (by simp [e]), pow_top, inf_top_eq] at s
    conv_lhs => rw [s, sup_assoc, sup_of_le_right (a := X ⊓ _) inf_le_right, sup_inf_assoc_of_le _ inf_le_right, ← pow_inf,
      F.K_inf_T_eq_bot (p.shift t) (by simp [e]) l]
    simp
  rw [values, ← c.down_inf_source, k, c.down_inf_source, c.down_off x]

theorem excess_values_left_eq_jets (u : On c.newᶜ U) (x : On (F.sites ∪ c.new)ᶜ X) : exc (F.values c φ U t) X = F.jets (shift t φ) U X := by
  rw [← F.exc_values_eq_jets_shift p e l u (On.mono x (by simp)), F.values_off p e l x]

theorem rk_values (u : On c.newᶜ U) : rk (F.values c φ U t) = F.jets (shift t φ) U ⊥ := by
  rw [← F.excess_values_left_eq_jets p e l u (Class.bot _), excess_bot₂]

end RankTwoForms.Square.Factor
