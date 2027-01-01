import AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms
import AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.Defs
import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.NoNode.HyperplaneCocycleStatement
import AnabelianGeometry.ProPGrothendieckConjecture.Main
import AnabelianGeometry.ProPGrothendieckConjecture.DifferentialForms.Main
import AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.LevelMaps
import AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part18
import AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part02
import AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.HyperellipticExamples.RationalFunctionFieldGenus

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField Polynomial
open AbsoluteGrothendieck.L0 (Qb)
theorem existsUnique_place_at_zero {k F : Type} [Field k] [Field F] [Algebra k F] {u : F} (n : Transcendental k u) (a : k⟮u⟯ = ⊤) : ∃! V : ValuationSubring F, (∀ c, algebraMap k F c ∈ V) ∧ u⁻¹ ∉ V := by
  classical
  have v : ∀ V : ValuationSubring F, (∀ c, algebraMap k F c ∈ V) ∧ u⁻¹ ∉ V → ∀ q : k[X], V.valuation (aeval u q) ≤ 1 ∧ (V.valuation (aeval u q) < 1 ↔ X ∣ q) := fun V ⟨b, c⟩ => by
    have l : ∀ q : k[X], V.valuation (aeval u q) ≤ 1 := fun q => (V.valuation_le_one_iff _).2 (by
      rw [aeval_eq_sum_range]; exact sum_mem fun i _ => by rw [Algebra.smul_def]; exact mul_mem (b _) (pow_mem ((V.mem_or_inv_mem u).resolve_right c) i))
    have m : ∀ q : k[X], V.valuation (aeval u (X * q)) < 1 := fun q => by rw [map_mul, map_mul, aeval_X]; exact mul_lt_one_of_lt_of_le ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ V u).2 (.inr c)) (l q)
    refine fun q => ⟨l q, fun o => X_dvd_iff.2 ?_, fun ⟨r, e⟩ => e ▸ m r⟩
    have := V.valuation.map_sub_lt o (m q.divX)
    rw [← map_sub, sub_eq_of_eq_add' (X_mul_divX_add q).symm, aeval_C, FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, map_eq_zero, ← map_inv₀] at this
    exact this.resolve_right (· (b _))
  have w : ∀ V W : ValuationSubring F, (∀ c, algebraMap k F c ∈ V) ∧ u⁻¹ ∉ V → (∀ c, algebraMap k F c ∈ W) ∧ u⁻¹ ∉ W → V ≤ W := fun V W b c x m => by
    obtain ⟨y, e⟩ := (RatFunc.algEquivOfTranscendental u n).surjective ⟨x, a.ge trivial⟩
    obtain rfl := (RatFunc.algEquivOfTranscendental_apply u n y).symm.trans (congrArg Subtype.val e)
    rw [← W.valuation_le_one_iff, map_div₀, (v W c _).1.eq_of_not_lt fun o => not_isUnit_X (y.isCoprime_num_denom.isUnit_of_dvd' ((v V b _).2.1 ?_) ((v W c _).2.1 o)), div_one]
    · exact (v W c _).1
    rw [← div_mul_cancel₀ (aeval u y.num) (b := aeval u y.denom) fun z => n ⟨_, y.denom_ne_zero, z⟩, map_mul, mul_comm]
    exact mul_lt_one_of_lt_of_le ((v V b _).2.2 ((v W c _).2.1 o)) ((V.valuation_le_one_iff _).2 m)
  refine existsUnique_of_exists_of_unique ?_ fun V W b c => (w V W b c).antisymm (w W V c b)
  let e := (IntermediateField.val _).comp (RatFunc.algEquivOfTranscendental u⁻¹ (mt IsAlgebraic.inv_iff.1 n)).toAlgHom
  obtain ⟨V, h⟩ := rep_ext e.toRingHom (RatFunc.inftyValuation k).valuationSubring
  refine ⟨V, fun c => e.commutes c ▸ (h _).2 ?_, fun o => ?_⟩
  · obtain rfl | c0 := eq_or_ne c 0
    exacts [by simp, (RatFunc.inftyValuation.C k c0).le]
  have := (h RatFunc.X).1 ((congrArg (· ∈ V) (RatFunc.algEquivOfTranscendental_X ..)).mpr o)
  rw [Valuation.mem_valuationSubring_iff, RatFunc.inftyValuation.X, ← WithZero.exp_zero, WithZero.exp_le_exp] at this
  omega
theorem existsUnique_place_at_natCast {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {t : Ω} (n : Transcendental k t) {M : IntermediateField k Ω} (e : M = k⟮t⟯) {u : M} (o : u = t) (c : ℕ) :
    ∃! V : ValuationSubring M, (∀ c, algebraMap k M c ∈ V) ∧ (u - c)⁻¹ ∉ V := by
  subst e
  refine existsUnique_place_at_zero (fun a => n (o ▸ isAlgebraic_iff.1 (by simpa using a.add (isAlgebraic_natCast c)))) (top_unique (.trans (b := k⟮u⟯) (lift_injective _ (by simp [o])).le
    (adjoin_simple_le_iff.2 (by simpa using add_mem (mem_adjoin_simple_self k (u - c)) (_root_.natCast_mem _ c)))))
end ProPGrothendieck
