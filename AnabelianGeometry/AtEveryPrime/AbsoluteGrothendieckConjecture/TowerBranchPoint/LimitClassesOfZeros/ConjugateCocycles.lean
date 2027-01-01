import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.LimitClassesOfZeros.ConjugateCocycles
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.LimitPlace
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.Defs

namespace AbsoluteGrothendieck.W82.Ls
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints AbsoluteGrothendieck.TowerFormsPoints.KY Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem grp_on_atEveryPrime {M : ModAtEveryPrime X} {z : PtAtEveryPrime M} {zn : ℕ → PtAtEveryPrime M} {e : ℕ → Fin (M.d + 1) → ℕ} (hs : SclAtEveryPrime z zn e) (N : ℕ)
    {U : Subgroup (padicInertiaSubgroup p)} (hU : z.Grp U) : (onAtEveryPrime z (zn N)).Grp U := by
  refine ⟨hU.1, hU.2.1, hU.2.2.1, fun u hu v hv j => ?_⟩
  change form ((zn N).c j) _ = _ * _ • form ((zn N).c j) _
  have h1 : ((u : padicInertiaSubgroup p) : padicAbsGaloisGroup p) • ((p : ℂ_[p]) ^ e N j) = (p : ℂ_[p]) ^ e N j :=
    (smul_pow' _ _ _).trans (congrArg (· ^ e N j)
      (map_natCast (MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] ((u : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) p))
  rw [hs N j, form_smul_left₄, form_smul_left₄, hU.2.2.2 u hu v hv j, AbsoluteGrothendieck.CrossedProductTowers.E3.galois_smul_mul_padicComplex, h1]
  ring

end

end AbsoluteGrothendieck.W82.Ls
