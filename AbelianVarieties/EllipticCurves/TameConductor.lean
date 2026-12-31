import AbelianVarieties.EllipticCurves.IsogenyPointCount
import AbelianVarieties.EllipticCurves.TorsionPoints
import AbelianVarieties.EllipticCurves.LocalPolynomial
import AbelianVarieties.EllipticCurves.MaximalUnramifiedSubfield
import AbelianVarieties.EllipticCurves.ReductionHomomorphism
import ForMathlib.Compatibility.MemLp

namespace Map
open WeierstrassCurve Polynomial IsLocalRing Function
open scoped Classical

instance instIsAlgClosedResidueFieldSubtypeMemValuationSubringValuationSubring {F Γ : Type*} [Field F] [IsAlgClosed F] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation F Γ) : IsAlgClosed (ResidueField v.valuationSubring) :=
  IsMaxUnram.isAlgClosed (F := F) (w := v) fun θ _ _ => ⟨θ, rfl⟩

instance instHenselianLocalRingSubtypeMemValuationSubringValuationSubringOfIsAlgClosed {F Γ : Type*} [Field F] [IsAlgClosed F] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation F Γ) : HenselianLocalRing v.valuationSubring := ⟨fun f fm a h _ => by
  obtain ⟨θ, hθ, h⟩ := exists_root_near (w := v) (x := algebraMap _ F a) fm
    (aeval_algebraMap_apply F a f ▸ (Valuation.mem_maximalIdeal_iff _ _).1 h)
  let t : v.valuationSubring := ⟨θ, sub_add_cancel θ _ ▸ add_mem h.le a.2⟩
  exact ⟨t, Subtype.ext ((aeval_algebraMap_apply F t f).symm.trans hθ),
    (Valuation.mem_maximalIdeal_iff _ _).2 h⟩⟩

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {π : R}
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] {V : WeierstrassCurve R}
  {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {w : Valuation (AlgebraicClosure K) Γ}
  {A : ValuationSubring (AlgebraicClosure K)} (hA : ∀ x, x ∈ A ↔ w x ≤ 1)
  [((V.baseChange K).baseChange (AlgebraicClosure K)).IsIntegral w.integer]
include hA

variable [PerfectField (ResidueField R)] (hπ : Irreducible π) (hΔ : V.Δ ≠ 0) (hV : ¬Depth π V 12)
  (le1 : ∀ r : R, w (algebraMap R _ r) ≤ 1) (π1 : w (algebraMap R _ π) < 1)
include hπ hΔ hV le1 π1

end Map
