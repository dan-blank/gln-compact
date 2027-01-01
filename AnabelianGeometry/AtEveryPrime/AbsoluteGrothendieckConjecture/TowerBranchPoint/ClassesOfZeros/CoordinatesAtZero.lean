import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.ClassesOfZeros.CoordinatesAtZero
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.Nonpersistence.EigensectionMultiplication
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.NonzeroMultiplier
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.ClassesOfZeros.BlockLimit
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.Statement


namespace AbsoluteGrothendieck.W82.Cm
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints Filter Topology AbsoluteGrothendieck.TowerFormsPoints.KY

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} {M M' : ModAtEveryPrime X}

theorem clu_of_eqv_of_fine_depth_zero_atEveryPrime (hcl : ClassesOfPointAtEveryPrime p) {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'} (s : StepAtEveryPrime z z') (hk : s.k = 0) {μ C : ℝ}
    (hf : s.Fine μ C) {x x' : z'.G.CC} (hx : z'.Cl x) (e : Eqv z'.β x x') {κ : z.G.CC} (h : s.Clu x κ) :
    s.Clu x' κ := by
  obtain ⟨κ0, hn, h2⟩ := cm_par_atEveryPrime s h
  obtain ⟨κ1, hn1, hd⟩ := hf.2.2.2.1 x hx
  have hx' := cm_cl_atEveryPrime hcl z' e hx
  obtain ⟨a, rfl⟩ := e
  have h3 : Eqv z.β κ0 (κ0 + z.β (s.π a)) := ⟨_, rfl⟩
  refine clu_of_eqv_of_depth_zero_atEveryPrime s hk (clu_of_norm_sub_le_atEveryPrime s hf hx' (cm_cl_atEveryPrime hcl z h3 hn.1) ?_) (eqv_beta_trans₂_atEveryPrime z (eqv_beta_symm₂_atEveryPrime z h3) h2)
  rw [show x + z'.β a - s.φ (κ0 + z.β (s.π a)) = (x - s.φ κ0) + (z'.β a - s.φ (z.β (s.π a))) by rw [map_add]; ring]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le ((hn.2 κ1 hn1.1).trans hd) (step_beta_atEveryPrime s hf.1.le hf.2.2.1 a))

open Classical in
theorem cm_one_atEveryPrime (hcl : ClassesOfPointAtEveryPrime p) {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'} (s : StepAtEveryPrime z z') (hk : s.k = 0) {μ C : ℝ}
    (hf : s.Fine μ C) {κ : z.G.CC} (h1 : z.m κ = 1) {x x' : z'.G.CC} (hx : z'.Cl x) (hx' : z'.Cl x')
    (h : s.Clu x κ) (h' : s.Clu x' κ) : Eqv z'.β x' x ∧ z'.m x = 1 := by
  obtain ⟨XX, hX⟩ := (hcl X M' z').2.2.2.1
  obtain ⟨y, hy, e⟩ := hX.2.2 x hx
  obtain ⟨y', hy', e'⟩ := hX.2.2 x' hx'
  have hs := (hf.2.2.2.2.1 XX hX κ (by unfold PtAtEveryPrime.Cl; rw [h1]; exact one_pos)).1
  have m1 : y ∈ XX.filter fun x' => s.Clu x' κ :=
    Finset.mem_filter.mpr ⟨hy, clu_of_eqv_of_fine_depth_zero_atEveryPrime hcl s hk hf hx (eqv_beta_symm₂_atEveryPrime z' e) h⟩
  have m2 : y' ∈ XX.filter fun x' => s.Clu x' κ :=
    Finset.mem_filter.mpr ⟨hy', clu_of_eqv_of_fine_depth_zero_atEveryPrime hcl s hk hf hx' (eqv_beta_symm₂_atEveryPrime z' e') h'⟩
  have h3 : 0 < z'.m y := hX.1 y hy
  have h4 : 0 < z'.m y' := hX.1 y' hy'
  have h5 := Finset.single_le_sum (f := fun w => z'.m w) (fun _ _ => Nat.zero_le _) m1
  refine ⟨?_, by rw [(cm_m_atEveryPrime hcl z' e).1]; omega⟩
  by_cases hne : y = y'
  · exact eqv_beta_trans₂_atEveryPrime z' (eqv_beta_symm₂_atEveryPrime z' e') (hne ▸ e)
  · have h2 := Finset.sum_le_sum_of_subset (f := fun w => z'.m w)
      (Finset.insert_subset m1 (Finset.singleton_subset_iff.mpr m2))
    rw [Finset.sum_pair hne] at h2
    omega

end

end AbsoluteGrothendieck.W82.Cm
