import Functoriality.SmallRank.AutomorphicForms.ConstantTerms.LocalHeckeRelation
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.HeckeIntegralRelation
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
  {β : Blocks n}
variable (F S0) in
def eR (t : ℝ) : (RR F S0)ˣ := ⟨(fun _ => Real.exp t, 1), (fun _ => Real.exp (-t), 1),
  Prod.ext (funext fun _ => by simp [← Real.exp_add]) (mul_one _),
  Prod.ext (funext fun _ => by simp [← Real.exp_add]) (mul_one _)⟩
theorem semilocalExp_add (s t : ℝ) : eR F S0 (s + t) = eR F S0 s * eR F S0 t :=
  Units.ext (Prod.ext (funext fun _ => Real.exp_add s t) (mul_one _).symm)
theorem semilocalExp_zero : eR F S0 0 = 1 := Units.ext (Prod.ext (funext fun _ => Real.exp_zero) rfl)
theorem continuous_semilocalExp : Continuous (eR F S0) := Units.continuous_iff.2
  ⟨by show Continuous fun t : ℝ => ((fun _ => Real.exp t, 1) : RR F S0); fun_prop,
   by show Continuous fun t : ℝ => ((fun _ => Real.exp (-t), 1) : RR F S0); fun_prop⟩
section lift
variable {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι]
theorem dn_pos : (0 : ℝ) < Fintype.card (InfinitePlace F) * Fintype.card ι := by
  have := Fintype.card_pos (α := InfinitePlace F)
  have := Fintype.card_pos (α := ι)
  positivity
theorem abDet_sc (t : ℝ) (l : GL ι (Af F S0)) : abDet (GeneralLinearGroup.scalar ι (eR F S0 t), l) =
    Real.exp (Fintype.card (InfinitePlace F) * Fintype.card ι * t + Real.log (finiteAdelicAbs F S0 l.val.det)) := by
  rw [Real.exp_add, Real.exp_log (finiteAdelicAbs_pos (gl_det_isUnit l)), abDet]
  congr 1
  simp [semilocalAbs, eR, ← Real.exp_nat_mul, mul_assoc]
end lift
instance blkNe (i : Fin β.r) : Nonempty (β.B i) := let ⟨a, h⟩ := β.surj i; ⟨⟨a, h⟩⟩
end SymplecticTransfer.HeckeIntegralRelation
