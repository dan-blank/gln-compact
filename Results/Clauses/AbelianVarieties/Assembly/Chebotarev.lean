import Results.Clauses.AbelianVarieties.Assembly.FinitePlaces
import Results.Clauses.IntegralRepresentations.Assembly
import Results.Clauses.IntegralRepresentations.AdmissibleSystems
import Results.Clauses.IntegralRepresentations.RationalPrimeSum

set_option autoImplicit false

namespace MainClauses.AbelianCuspForms

open MainClauses.IntegralRep in
theorem numberFieldArithmeticProperties_of_adicSum (hraw : IntegerTracesPurityOverSubfields) (hsum : AdicPrimeSum) : NumberFieldArithmeticProperties :=
  have hsub := sub_facts places frobenius
  numberFieldArithmeticProperties_of_steps hraw (polynomial_fields hraw hsub newton trace_pow
      (conjugate_powers hraw hsub (cyclotomic_place places) embedding places series flag_charpoly irred_map split_unique iso_charpoly))
    (prime_sum hsum induce reciprocity (induced_frobenius hsub) high_degree hsub places frobenius series flag_charpoly) («matches» discr) transport

open MainClauses.IntegralRep in
theorem numberFieldArithmeticProperties_holds : NumberFieldArithmeticProperties := numberFieldArithmeticProperties_of_adicSum (raw places (sub_facts places frobenius) finite_change series flag_charpoly split_unique iso_charpoly sub) adicRepresentationSum_holds

end MainClauses.AbelianCuspForms
