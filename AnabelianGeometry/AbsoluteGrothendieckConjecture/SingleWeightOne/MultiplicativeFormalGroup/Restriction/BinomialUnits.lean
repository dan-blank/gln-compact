import AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeFormalGroup.Restriction.InvariantDerivations

namespace AbsoluteGrothendieck.MultivariableSenOperator.Leaf

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.LeafG AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.KummerRestrictionMaps AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable (S : W4Base p Cp G) (hgh : S.g = S.h)

def linearCoordAddHom (i : Fin S.g) : padicRationalSpace p S.h →+ Cp where
  toFun a := S.lin a i
  map_zero' := by rw [AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA.aedeca_lin_zero]; rfl
  map_add' a b := by rw [AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA.aedeca_lin_add]; rfl

theorem continuous_lin_apply₂ (i : Fin S.g) : Continuous fun a : padicRationalSpace p S.h => S.lin a i := by
  induction i using Fin.cases with
  | zero =>
    have : (fun a : padicRationalSpace p S.h => S.lin a 0) = fun a => ∑ j, S.c j a * S.ta j := by
      funext a
      simp [W4Base.lin, W4Base.be]
    rw [this]
    exact continuous_finsetSum _ fun j _ => (S.c_cont j).mul continuous_const
  | succ l =>
    have : (fun a : padicRationalSpace p S.h => S.lin a l.succ) = fun a => S.up l a := by
      funext a
      simp [W4Base.lin]
    rw [this]
    exact S.up_cont l

theorem lin_padicInt_smul (z : ℤ_[p]) (v : padicRationalSpace p S.h) (i : Fin S.g) :
    S.lin ((z : ℚ_[p]) • v) i = S.ι z * S.lin v i := by
  have hf : Continuous fun z : ℤ_[p] => S.lin ((z : ℚ_[p]) • v) i :=
    (continuous_lin_apply₂ S i).comp (continuous_subtype_val.smul continuous_const)
  have hg : Continuous fun z : ℤ_[p] => S.ι z * S.lin v i := S.ι_cont.mul continuous_const
  have h := PadicInt.denseRange_natCast.equalizer hf hg (funext fun n => by
    show S.lin (((n : ℤ_[p]) : ℚ_[p]) • v) i = S.ι n * S.lin v i
    rw [PadicInt.coe_natCast, Nat.cast_smul_eq_nsmul, map_natCast]
    have := map_nsmul (linearCoordAddHom S i) n v
    simp only [linearCoordAddHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at this
    rw [this, nsmul_eq_mul])
  exact congrFun h z

end

end AbsoluteGrothendieck.MultivariableSenOperator.Leaf
