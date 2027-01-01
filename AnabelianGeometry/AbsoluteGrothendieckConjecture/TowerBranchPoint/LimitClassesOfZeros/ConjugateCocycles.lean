import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.LimitClassesOfZeros.PointsAgreeOnCurve
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.LimitClassesOfZeros.Main

namespace AbsoluteGrothendieck.W82.Ls
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints AbsoluteGrothendieck.TowerFormsPoints.KY Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable {X : Ctx p} {A : Arith X}

theorem relIndex_automorphismPairs_ne_zero_of_le {n : ℕ} (G : GaussField₂ p n) {S : Subgroup (RingAut G.CC × padicInertiaSubgroup p)} {U U' : Subgroup (padicInertiaSubgroup p)}
    (hS : S.relIndex (automorphismPairs G U) ≠ 0) (hle : U' ≤ U) : S.relIndex (automorphismPairs G U') ≠ 0 :=
  relIndex_ne_zero_of_pigeonhole _ _ _ fun γ hγ => exists_ne_inv_mul_mem_of_relIndex S (automorphismPairs G U) hS γ fun i => ⟨hle (hγ i).1, (hγ i).2⟩

theorem grp_on {M : Mod X} {z : Pt M} {zn : ℕ → Pt M} {e : ℕ → Fin (M.d + 1) → ℕ} (hs : Scl z zn e) (N : ℕ)
    {U : Subgroup (padicInertiaSubgroup p)} (hU : z.Grp U) : (on z (zn N)).Grp U := by
  refine ⟨hU.1, hU.2.1, hU.2.2.1, fun u hu v hv j => ?_⟩
  change form ((zn N).c j) _ = _ * _ • form ((zn N).c j) _
  have h1 : ((u : padicInertiaSubgroup p) : padicAbsGaloisGroup p) • ((p : ℂ_[p]) ^ e N j) = (p : ℂ_[p]) ^ e N j :=
    (smul_pow' _ _ _).trans (congrArg (· ^ e N j)
      (map_natCast (MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] ((u : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) p))
  rw [hs N j, form_smul_left₄, form_smul_left₄, hU.2.2.2 u hu v hv j, AbsoluteGrothendieck.CrossedProductTowers.E3.galois_smul_mul_padicComplex, h1]
  ring

end
end AbsoluteGrothendieck.W82.Ls
