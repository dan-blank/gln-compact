import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.ZerosNearCusps.CuspClassesAtPoints
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.ClassesOfZeros.CoordinatesAtZero
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.ClassesOfZeros.ScaledPointExponents


namespace AbsoluteGrothendieck.W82.G3
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints Filter Topology AbsoluteGrothendieck.TowerFormsPoints.KY

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} {M M1 M' : ModAtEveryPrime X} {z : PtAtEveryPrime M} {z1 : PtAtEveryPrime M1} {z' : PtAtEveryPrime M'}
  {j : M1.B →ₗ[ℤ_[p]] M.B} {ι : Fin (M.d + 1) ≃ Fin (M1.d + 1)} {φ : z.G.CC ≃+* z1.G.CC}

theorem sub_form_apply_eq_atEveryPrime (hs : SubAtEveryPrime z z1 j ι φ) (i : Fin (M.d + 1)) (v : X.F) (hv : v ∈ M1.V) : fmAtEveryPrime z1 (ι i) v = fmAtEveryPrime z i v := by
  simp only [fmAtEveryPrime]
  rw [hs.2.2.1, ← hs.2.1 v hv]

theorem sub_map_lin_atEveryPrime (hs : SubAtEveryPrime z z1 j ι φ) (a : Fin (M.d + 1) → ℂ_[p]) : φ (linAtEveryPrime z a) = linAtEveryPrime z1 (a ∘ ι.symm) := by
  rw [linAtEveryPrime, linAtEveryPrime, map_sum, ← ι.sum_comp]
  exact Finset.sum_congr rfl fun i _ => by simp [hs.2.2.2.2.1, hs.2.2.2.2.2]

theorem sub_beta_eq_map_atEveryPrime (hs : SubAtEveryPrime z z1 j ι φ) (a : M1.B) : z1.β a = φ (z.β (j a)) := by
  rw [show z.β (j a) = linAtEveryPrime z fun i => form (z.c i) (j a) from rfl, sub_map_lin_atEveryPrime hs]
  exact Finset.sum_congr rfl fun i _ => by simp [← hs.2.2.1]

end

end AbsoluteGrothendieck.W82.G3
