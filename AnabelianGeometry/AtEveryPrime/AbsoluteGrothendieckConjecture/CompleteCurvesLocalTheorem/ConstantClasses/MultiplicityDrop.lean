import AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ConstantClasses.MultiplicityDrop
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SurfaceGroupClasses.ClosedGroupStatements

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.OneCuspConstantClasses
open AbsoluteGrothendieck.ClosedSurfaceClasses.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup Filter Topology Matrix
open AbsoluteGrothendieck.L0 (KK Eqv Tors Hol val es form chi onZ onS IsEig dd ThetaConnection FunAuxiliaryStatement BaseChangeStatement toV Bare)

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem point_beta_neg₃_atEveryPrime {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (a : M.B) : z.β (-a) = -z.β a := by
  simp only [PtAtEveryPrime.β, form, Pi.neg_apply, map_neg, neg_mul, Finset.sum_neg_distrib, mul_neg]

theorem point_eqv_symm₂_atEveryPrime {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) {x y : z.G.CC} (h : Eqv z.β x y) : Eqv z.β y x := by
  obtain ⟨a, rfl⟩ := h
  exact ⟨-a, by rw [point_beta_neg₃_atEveryPrime]; ring⟩

theorem familyContainsLevel_of_multiplicityDrops₃_atEveryPrime (hC : ClassesOfPointAtEveryPrime p) (hD : MultiplicityDropsAtEveryPrime p) : FamilyContainsLevelAtEveryPrime p := by
  intro X Q hQ
  have key : ∀ (n : ℕ) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M), Q M z → (∀ x, z.Cl x → z.eta x = 0 → z.m x ≤ n) →
      ∃ (M' : ModAtEveryPrime X) (z' : PtAtEveryPrime M'), Q M' z' ∧ z'.Level := by
    intro n
    induction n with
    | zero => exact fun M z hz h => ⟨M, z, hz, fun x hx h0 => absurd (h x hx h0) (not_le.mpr hx)⟩
    | succ n ih =>
      intro M z hz h
      obtain ⟨hd, hev⟩ := hQ M z hz
      obtain ⟨k0, hk0⟩ := hD X M z hd
      obtain ⟨k, ⟨M', z', s, hk, hf, hst, hN⟩, hk'⟩ := (hev.and (eventually_ge_atTop k0)).exists
      obtain ⟨N, h1, h2⟩ := (hN.and (hk0 M' z' s hf (hk ▸ hk') hst)).exists
      refine ih M' (s.pt N) h1 fun x' a b => ?_
      obtain ⟨x, c, d, e⟩ := h2 x' a b
      have := h x c d
      omega
  intro M z hz
  have hc := hC X M z
  obtain ⟨XX, hXX⟩ := hc.2.2.2.1
  refine key M.R M z hz fun x hx _ => ?_
  obtain ⟨x0, h0, h1⟩ := hXX.2.2 x hx
  have h2 := hc.2.2.2.2.1 XX hXX
  have h3 := Finset.single_le_sum (f := fun x => z.m x) (fun _ _ => Nat.zero_le _) h0
  rw [((hc.2.2.2.2.2.2.1 x0).2.2.2.1 x h1).1]
  omega

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.OneCuspConstantClasses
