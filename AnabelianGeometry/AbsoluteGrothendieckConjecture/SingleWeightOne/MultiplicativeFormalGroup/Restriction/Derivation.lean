import AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeFormalGroup.Restriction.BinomialUnits

namespace AbsoluteGrothendieck.MultivariableSenOperator.Leaf

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.LeafG AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RestrictionMapIdentities MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable (S : W4Base p Cp G) (hgh : S.g = S.h)

theorem ainf_ext {M : Type*} [AddCommGroup M] (F H : S.Ainf →+ M)
    (h : ∀ a f, F (S.mono a f) = H (S.mono a f)) (x : S.Ainf) : F x = H x := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  induction y using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add y z hy hz => rw [map_add, map_add, map_add, hy, hz]
  | single a f => exact h a f

end

end AbsoluteGrothendieck.MultivariableSenOperator.Leaf
