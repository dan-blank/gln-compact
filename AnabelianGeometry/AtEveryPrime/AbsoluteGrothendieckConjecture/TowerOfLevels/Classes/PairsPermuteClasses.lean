import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.Classes.PairsPermuteClasses
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.Classes.TransportChains02
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.Classes.ClusterTransport02

namespace AbsoluteGrothendieck.LevelTower.Cl
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix

noncomputable section
open Classical AbsoluteGrothendieck.LevelTower.Dc AbsoluteGrothendieck.LevelTower.Nl AbsoluteGrothendieck.LevelTower.Vt
variable {p : ℕ} [Fact p.Prime]

theorem cl_eq_eqv_atEveryPrime {X : CtxAtEveryPrime p} {M : L0.ModAtEveryPrime X} (z : PtAtEveryPrime M) {w u : z.G.CC} {c c' a : M.B}
    (h : w + z.β c' = u + z.β c + z.β a) : Eqv z.β u w :=
  ⟨c + a - c', by rw [cl_beta_sub_atEveryPrime, cl_beta_add_atEveryPrime]; linear_combination h⟩

theorem cl_fix_atEveryPrime {X : CtxAtEveryPrime p} {M : L0.ModAtEveryPrime X} (z : PtAtEveryPrime M) {x u : z.G.CC} (δ : z.G.De) {n : M.B}
    (h1 : Eqv z.β x (δ.1 x)) (h2 : u = δ.1 x + z.β n) : Eqv z.β x u := cl_eqv_trans_atEveryPrime z h1 ⟨n, h2⟩

theorem cl_cg_atEveryPrime (hI : ClassesOfPointAtEveryPrime p) {X : CtxAtEveryPrime p} {M : L0.ModAtEveryPrime X} (z : PtAtEveryPrime M) {x u : z.G.CC} (δ : z.G.De) (k : ℕ)
    {c c' a b n : M.B} (h : x + z.β c' = u + z.β c + z.β ((p : ℤ_[p]) ^ k • a)) (h1 : Eqv z.β x (δ.1 x))
    (h2 : u = δ.1 x + z.β n) (h3 : ∀ i, (p : ℤ_[p]) ^ k ∣ z.P x δ i - b i) (i : Fin M.h) :
    (p : ℤ_[p]) ^ k ∣ c' i - (c + b + n) i := by
  have hP : z.β (z.P x δ) = δ.1 x - x := by
    obtain ⟨d, hd⟩ := h1
    exact Classical.epsilon_spec (p := fun a => z.β a = δ.1 x - x) ⟨d, by rw [hd]; ring⟩
  have e : c' = z.P x δ + n + c + (p : ℤ_[p]) ^ k • a := cl_beta_inj_atEveryPrime hI z (by
    rw [cl_beta_add_atEveryPrime, cl_beta_add_atEveryPrime, cl_beta_add_atEveryPrime, hP]
    linear_combination h + h2)
  obtain ⟨d, hd⟩ := h3 i
  refine ⟨d + a i, ?_⟩
  rw [e]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination hd

end

end AbsoluteGrothendieck.LevelTower.Cl
