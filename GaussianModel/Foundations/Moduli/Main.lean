import GaussianModel.Foundations.Moduli.Primes
import GaussianModel.Foundations.Moduli.Tripod.Main
import GaussianModel.Foundations.Moduli.Subcurve.Swaps
import GaussianModel.Foundations.Moduli.Integers.Fields
import GaussianModel.Foundations.Nullstellensatz.CocycleCorrection.Complements
import GaussianModel.Foundations.Lines.Main
import GaussianModel.Foundations.Moduli.Regular.Main
import GaussianModel.Foundations.Moduli.Regular.Flat
import GaussianModel.Foundations.Moduli.Germ.Main
import GaussianModel.Foundations.Moduli.Crossings.Main
import GaussianModel.Foundations.Moduli.Invariant.Main
import GaussianModel.Foundations.Moduli.Subcurve.Main
import GaussianModel.Foundations.Moduli.Integers.Main
import GaussianModel.Foundations.Moduli.Matrices.Geometry
import GaussianModel.Foundations.Moduli.Height.Main
import GaussianModel.Foundations.Moduli.PrimeMultiplicityOne.Main
import GaussianModel.Foundations.Moduli.Integers.Enlargement
import GaussianModel.Foundations.Motives.Crossings.LocalBounds
import GaussianModel.Foundations.Nullstellensatz.Flat.Main

namespace GaussianFoundations.Moduli.SmoothCurve
open Galois (PartialFieldEmb)
variable {L : Lin} [World L] [Sheaves L] [Places L] (c : SmoothCurve L)

theorem exists_moduli_curve : ∃ c₀ : SmoothCurve L, c₀.field = c.moduli ∧ c₀.moduli = c₀.field ∧ c.Covers c₀ ∧ ∀ p, c₀.HasChar p → c.HasChar p := by
  obtain ⟨B, ξ, m, b, n⟩ := HasSubbundlesInSubfields.out c c.flowing_moduli
  obtain ⟨c₀, l, covers, ⟨q, p, same⟩, char⟩ := HasSubcurves.out c c.flowing_moduli m b n
  have e := same.moduli_eq p covers.consts
  have e' := l.antisymm (e ▸ c₀.moduli_le)
  exact ⟨c₀, e', e.trans e'.symm, covers, char⟩

section
variable {L' : Lin} [World L'] [Sheaves L'] [Places L'] (c' : SmoothCurve L')

theorem shared : {p | c.HasChar p ∧ c'.HasChar p}.Infinite := by
  obtain ⟨d, -, own, -, char⟩ := c.exists_moduli_curve
  obtain ⟨d', -, own', -, char'⟩ := c'.exists_moduli_curve
  exact ((Counted.out d (d.rigid own)).infinite (Counted.out d' (d'.rigid own'))).mono fun p => .imp (char p) (char' p)

end

theorem riemann (c : SmoothCurve L) : RiemannHypothesis :=
  let ⟨c₀, _, own, _⟩ := c.exists_moduli_curve
  Crossings.riemann_of_rigid (c₀.rigid own)

end GaussianFoundations.Moduli.SmoothCurve
