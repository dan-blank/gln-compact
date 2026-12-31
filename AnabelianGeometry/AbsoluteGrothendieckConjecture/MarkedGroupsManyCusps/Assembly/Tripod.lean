import AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.Statement
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Main
namespace AbsoluteGrothendieck.MagnusFoxCusps.Top
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.MagnusFoxCusps

variable (p : ℕ) [Fact p.Prime]

theorem atCusp_res {H0 H1 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    (ρ : H0 →* MulAut F) (hA : isJointlyContinuousAction p H0 F ρ) (z : F)
    (hz : AtCusp p ρ z) (V : Subgroup F) (y : V) (hy : Cyc (y : F) = Cyc z ⊓ V) (h : H1 ≤ H0)
    (ρ1 : H1 →* MulAut V) (hρ : ∀ (σ : H1) (v : V), ((ρ1 σ v : V) : F) = ρ ⟨σ, h σ.2⟩ v) :
    ∃ e : Multiplicative ℤ_[p] →* V, Continuous e ∧ e (Multiplicative.ofAdd 1) = y ∧
      ∀ σ : H1, ρ1 σ y = e (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p))) := by
  obtain ⟨e, he, he1, heσ⟩ := hz
  have hyz : (y : F) ∈ Cyc z ⊓ V := hy ▸ CuspGroups₂.grp_self (y : F)
  have hyz1 : (y : F) ∈ Cyc (e (Multiplicative.ofAdd 1)) := by rw [he1]; exact hyz.1
  obtain ⟨a, ha⟩ := (CuspDistribution.kap_range p e he (y : F)).1 hyz1
  let f : Multiplicative ℤ_[p] →* F := e.comp (CuspGroups₂.padicMulHom p a)
  have hf : Continuous f := he.comp (CuspGroups₂.padicMulHom_cont p a)
  have hf1 : f (Multiplicative.ofAdd 1) = y := by
    show e (CuspGroups₂.padicMulHom p a (Multiplicative.ofAdd 1)) = y
    rw [CuspGroups₂.padicMulHom_apply₂, toAdd_ofAdd, mul_one, ha]
  have hfV : ∀ u, f u ∈ V := by
    intro u
    have h1 := CuspGroups₂.padicInt_hom_mem_cyc p f hf u
    rw [hf1, hy] at h1
    exact h1.2
  refine ⟨f.codRestrict V hfV, hf.subtype_mk _, Subtype.ext hf1, fun σ => Subtype.ext ?_⟩
  rw [hρ]
  have hc : Continuous (ρ ⟨σ, h σ.2⟩) := hA.comp (continuous_const.prodMk continuous_id)
  have key := CuspGroups₂.grp_loc_ext p (ρ ⟨σ, h σ.2⟩) hc e he (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p)) 1
    (by rw [he1, heσ]; simp) a
  rw [ha] at key
  rw [key]
  show _ = e (CuspGroups₂.padicMulHom p a (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p))))
  rw [CuspGroups₂.padicMulHom_apply₂, toAdd_ofAdd, mul_comm a]
  simp

end AbsoluteGrothendieck.MagnusFoxCusps.Top
