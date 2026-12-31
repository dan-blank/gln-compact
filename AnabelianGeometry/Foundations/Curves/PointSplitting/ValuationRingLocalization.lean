import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

section
variable {K : Type} [Field K] {O : Type} [CommRing O] (f : O →+* K)

def ValuationCentre (v : ValuationSubring K) (hv : ∀ o, f o ∈ v) : Ideal O :=
  Ideal.comap (f.codRestrict v hv) (IsLocalRing.maximalIdeal v)

instance isPrime_valuationCentre [IsDomain O] (v : ValuationSubring K) (hv : ∀ o, f o ∈ v) : (ValuationCentre f v hv).IsPrime :=
  Ideal.comap_isPrime _ _

end

end Hzk
end G
end PadicSections
