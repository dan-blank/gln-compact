import AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.SingleRepresentationInvariance.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.Example.RankOneBase

namespace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Tate

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.R AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.SingleRepresentationInvariance

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

def characterValueInt (P : discreteValuedGaloisData p Cp G) (σ : G) : ℤ_[p] := ((P.chi σ : ℤ_[p]ˣ) : ℤ_[p])

theorem ultrametric_norm_sub_le_max₇ (x y : Cp) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg, ← norm_neg y]
  exact IsUltrametricDist.norm_add_le_max x (-y)

theorem ultrametric_norm_add_le_max (x y : Cp) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ :=
  IsUltrametricDist.norm_add_le_max x y

theorem rankOneBase_representation_sub_apply (P : discreteValuedGaloisData p Cp G) (σ : G) (v : Fin (rankOneBase P).h → ℤ_[p])
    (i : Fin (rankOneBase P).h) :
    (latticeRepresentation (rankOneBase P) σ v - v) i = characterValueInt P σ * v i - v i := by
  apply Subtype.ext
  show ((rankOneBase P).act σ (latticeInclusion (rankOneBase P) v) i : ℚ_[p]) - (v i : ℚ_[p]) = _
  have h : (rankOneBase P).act σ (latticeInclusion (rankOneBase P) v) i
      = (characterValueInt P σ : ℚ_[p]) * (v i : ℚ_[p]) := rfl
  rw [h]; push_cast; ring

end

end AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Tate
