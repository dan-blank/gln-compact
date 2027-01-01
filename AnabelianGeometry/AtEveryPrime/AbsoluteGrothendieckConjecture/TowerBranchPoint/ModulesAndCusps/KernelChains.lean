import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.ModulesAndCusps.KernelChains
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.Cofinality.WeightOneKernel
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TransportRankOne.TransportsAndPairs.ConjugationSymmetry
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.Statement
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.Statement

namespace AbsoluteGrothendieck.W82.Md
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem isOpen_le_normal_of_kernelChain_atEveryPrime {X : CtxAtEveryPrime p} {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) {W : Subgroup X.F}
    (hW : IsKernelChainAtEveryPrime V W) : IsOpen (W : Set X.F) ∧ W ≤ V ∧ ∀ v ∈ V, ∀ w ∈ W, v * w * v⁻¹ ∈ W := by
  induction hW with
  | refl => exact ⟨hV, le_rfl, fun v hv w hw => V.mul_mem (V.mul_mem hv hw) (V.inv_mem hv)⟩
  | step M k W _ hF hk ih =>
    obtain ⟨-, hle, hn⟩ := ih
    have hW : ∀ v, v ∈ W ↔ v ∈ AbsoluteGrothendieck.TransportRankOne.Cof.abModPowKernel₃AtEveryPrime M k := fun v => by
      rw [hk v, AbsoluteGrothendieck.TransportRankOne.Cof.isModPowerKernel_modPowerKernel_atEveryPrime M k v]
    refine ⟨?_, fun v hv => hle ((hk v).1 hv).1, fun v hv w hw => ?_⟩
    · have e : (W : Set X.F) = AbsoluteGrothendieck.TransportRankOne.Cof.abModPowKernel₃AtEveryPrime M k := Set.ext hW
      rw [e]
      exact AbsoluteGrothendieck.TransportRankOne.Cof.isOpen_modPowerKernel_atEveryPrime M k
    · obtain ⟨hwM, hwd⟩ := (hk w).1 hw
      have hN : ∀ u, u ∈ M.V ↔ v * u * v⁻¹ ∈ M.V := fun u => ⟨fun hu => hn v hv u hu, fun hu => by
        have h1 := hn v⁻¹ (V.inv_mem hv) _ hu
        rwa [show v⁻¹ * (v * u * v⁻¹) * v⁻¹⁻¹ = u by group] at h1⟩
      obtain ⟨-, -, act, c, up, U, hP, -, -⟩ := M.ex
      obtain ⟨f, hf⟩ := AbsoluteGrothendieck.TransportRankOne.Pair.exists_linearMap_ab_conj₃_atEveryPrime p X M act hP hF v hN
      refine (hk _).2 ⟨hn v hv w hwM, fun i => ?_⟩
      choose a ha using hwd
      have e : M.ab w = (p : ℤ_[p]) ^ k • a := funext fun i => by rw [Pi.smul_apply, smul_eq_mul, ha i]
      rw [← hf w hwM, e, map_smul, Pi.smul_apply, smul_eq_mul]
      exact dvd_mul_right _ _

end

end AbsoluteGrothendieck.W82.Md
