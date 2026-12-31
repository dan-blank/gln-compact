import AnabelianGeometry.ProPGrothendieckConjecture.FreeQuotientExamples.PuncturedLine
import AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.NonabelianOpenSubgroups
import AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.QuotientExtensionGroup

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck IntermediateField Polynomial
open AbsoluteGrothendieck.L0 (Qb)
theorem not_mem_adjoin_prime_pow {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {y : Ω} {q : ℕ} (h : q.Prime) (n : Transcendental K (y ^ q)) : y ∉ K⟮y ^ q⟯ := fun m => by
  obtain ⟨z, e⟩ := (RatFunc.algEquivOfTranscendental _ n).surjective ⟨y, m⟩
  have : z ^ q = RatFunc.X := (RatFunc.algEquivOfTranscendental _ n).injective (Subtype.ext (by rw [map_pow, e, RatFunc.algEquivOfTranscendental_X]; rfl))
  classical
  have := congrArg (fun x => WithZero.log (RatFunc.inftyValuation K x)) this
  simp only [map_pow, RatFunc.inftyValuation.X, WithZero.log_pow, WithZero.log_exp, nsmul_eq_mul] at this
  exact h.not_dvd_one (Int.natCast_dvd_natCast.1 ⟨_, this.symm⟩)
end ProPGrothendieck
