import Results.Clauses.IntegralRepresentations.Burnside
import Results.Clauses.IntegralRepresentations.Flags
import Results.Clauses.IntegralRepresentations.CompositionSeries
import Results.Clauses.IntegralRepresentations.PowerSums
import Results.Clauses.IntegralRepresentations.FrobeniusElements
import Results.Clauses.IntegralRepresentations.FinitePlaces
import Results.Clauses.IntegralRepresentations.CyclotomicCharacter
import Results.Clauses.IntegralRepresentations.JordanHolder
import Results.Clauses.IntegralRepresentations.ScalarDescent
import Results.Clauses.IntegralRepresentations.TransportOfStructure
import Results.Clauses.IntegralRepresentations.Towers
import Results.Clauses.IntegralRepresentations.InducedCharacter
import Results.Clauses.IntegralRepresentations.EulerProducts
import Results.Clauses.IntegralRepresentations.ConjugateConstituents
import Results.Clauses.IntegralRepresentations.NumberFieldPrimeSum
import Results.Clauses.IntegralRepresentations.PadicModel
import Results.Clauses.IntegralRepresentations.Purity
import Results.Clauses.IntegralRepresentations.RiemannHypothesis
import Results.Clauses.IntegralRepresentations.FrobeniusReciprocity
import Results.Clauses.IntegralRepresentations.GammaGrowth
import Results.Clauses.IntegralRepresentations.ConstituentGrowth
import Results.Clauses.IntegralRepresentations.InducedCharacteristicPolynomial
import Results.Clauses.IntegralRepresentations.InducedConjugates
import Results.Clauses.IntegralRepresentations.GammaShifts
import Results.Clauses.IntegralRepresentations.Poles
import Results.Clauses.IntegralRepresentations.CompletionUniqueness
import Results.Clauses.IntegralRepresentations.FunctionalEquation


namespace MainClauses.IntegralRep

theorem main_of (hraw : IntegerTracesPurityOverSubfields) (hsum : AdicPrimeSum) (hgrowth : AdicLFunctionGrowth) (hcompl : AdicFamilyCompletion) :
    Main := by
  have hsub := sub_facts places frobenius
  have hsf := series_facts series flag_charpoly split_unique iso_charpoly subquotient charpoly_of_traces
  have hcyc := cyclotomic_facts places
  have hconj := conjugate_powers hraw hsub (cyclotomic_place places) embedding places series flag_charpoly irred_map split_unique
    iso_charpoly
  have hnumberFieldArith := numberFieldArithmeticProperties_of_steps hraw (polynomial_fields hraw hsub newton trace_pow hconj)
    (prime_sum hsum induce reciprocity (induced_frobenius hsub) high_degree hsub places frobenius series flag_charpoly) («matches» discr) transport
  have hmod := model hnumberFieldArith entries restriction hsf places irred_map split_unique flag_charpoly series charpoly_of_traces
  have hone := one_constituent hmod hnumberFieldArith places frobenius «local» hcyc shift
  have hpur := purity hnumberFieldArith hmod hsf places frobenius embedding iso_charpoly int_root weight_part
  have hc := completion_one (growth hnumberFieldArith hgrowth) (adic hnumberFieldArith induce_closed induced_charpoly) hcompl shifts poles regroup order
  intro K _ _ ℓ _
  exact ⟨basics hsf frobenius «local» places embedding hcyc K ℓ, hpur K ℓ,
    riemann hnumberFieldArith hmod hpur hone hsf places frobenius «local» embedding product any_set K ℓ,
    pieces hone hsf places frobenius «local» product any_set K ℓ,
    functional_equation (completion hnumberFieldArith hc) (unique divisors) weak shifts_inj K ℓ, continuation hnumberFieldArith hc K ℓ,
    coefficients places hsf hpur iso_charpoly K ℓ⟩

end MainClauses.IntegralRep
