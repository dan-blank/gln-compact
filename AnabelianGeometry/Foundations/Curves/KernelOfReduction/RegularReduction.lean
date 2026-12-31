import Mathlib
import AnabelianGeometry.Foundations.Curves.GoodReduction.EqualCharacteristicStatements
import AnabelianGeometry.Foundations.Curves.KernelOfReduction.RankOneStatements
import AnabelianGeometry.Foundations.CurvesGoodReduction.KernelOfReduction.LocalEstimate
import AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.BasicProperties

namespace PadicSections
namespace G
namespace V

open PadicSections.V

open B

theorem unif_eqG {K L : Type} [Field K] [Field L] [Algebra K L] {V : HPlace K L} {a b : L}
    (ha : IsUnif V a) (hb : IsUnif V b) : V.1.valuation a = V.1.valuation b :=
  le_antisymm (hb.2 a ha.1) (ha.2 b hb.1)

theorem exponent_nonneg_of_mem_place {K L : Type} [Field K] [Field L] [Algebra K L] {V : HPlace K L} {a π : L}
    (hπ : IsUnif V π) {n : ℤ} (hv : V.1.valuation a = V.1.valuation π ^ n) (ha : a ∈ V.1) :
    0 ≤ n := by
  by_contra hn
  have h1 : V.1.valuation a ≤ 1 := (V.1.valuation_le_one_iff a).2 ha
  rw [hv] at h1
  have hπ0 : V.1.valuation π ≠ 0 := Voc_unif_ne_zero V hπ
  obtain ⟨m, hm⟩ : ∃ m : ℕ, -n = (m : ℤ) := ⟨(-n).toNat, by omega⟩
  have e : V.1.valuation π ^ n * V.1.valuation π ^ (m : ℤ) = 1 := by
    rw [← zpow_add₀ hπ0, ← hm, add_neg_cancel, zpow_zero]
  have hlt : V.1.valuation π ^ (m : ℤ) < 1 := by
    rw [zpow_natCast]; exact pow_lt_one₀ zero_le hπ.1 (by omega)
  have hpos : 0 < V.1.valuation π ^ n := zpow_pos (pos_iff_ne_zero.2 hπ0) n
  have h2 := mul_lt_mul_of_pos_left hlt hpos
  rw [e, mul_one] at h2
  exact absurd h1 (not_le.2 h2)

section NP

variable {E : Type} [Field E] {O : ValuationSubring E} {F : Type} [Field F] [Algebra E F]
  {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]

open Classical in
theorem redDiv_applyG (G : GoodRed E O F Fb) (h : G.DegreeOnePlaceReductionUnique)
    (hdeg : ∀ V : HPlace E F, V.deg = 1) (D : HDiv E F)
    (W' : HPlace (IsLocalRing.ResidueField O) Fb) :
    G.redDiv2 h D W' = ∑ V ∈ D.support, if G.redPt2 h V (hdeg V) = W' then D V else 0 := by
  unfold GoodRed.redDiv2
  rw [Finsupp.liftAddHom_apply, Finsupp.sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun V _ => ?_
  rw [dif_pos (hdeg V), Finsupp.singleAddHom_apply, Finsupp.single_apply]

end NP

end V
end G
end PadicSections
