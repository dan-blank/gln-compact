import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.Statement02
import ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.LevelTower.Yy
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix
noncomputable section
open AbsoluteGrothendieck.W77 (NonprincipalUltrafilter)
variable {p : ℕ} [Fact p.Prime]

theorem exists_eventually_eq_of_eventually_mem_finite {α : Type} (s : Set α) (hs : s.Finite) (f : ℕ → α) (h : ∀ᶠ t in NonprincipalUltrafilter, f t ∈ s) :
    ∃ a, ∀ᶠ t in NonprincipalUltrafilter, f t = a := by
  obtain ⟨a, -, ha⟩ := Ultrafilter.eq_pure_of_finite_mem (f := (hyperfilter ℕ).map f) hs h
  refine ⟨a, ?_⟩
  have h1 : ({a} : Set α) ∈ (hyperfilter ℕ).map f := by rw [ha]; simp
  exact h1

theorem finite_bidegree_monomials (n δ : ℕ) : {d : (Fin n ⊕ Fin n) →₀ ℕ |
    Finsupp.weight (Sum.elim (fun _ => ((1, 0) : ℕ × ℕ)) fun _ => (0, 1)) d = (δ, δ)}.Finite := by
  have h : ∀ d : (Fin n ⊕ Fin n) →₀ ℕ,
      (Finsupp.weight (Sum.elim (fun _ => ((1, 0) : ℕ × ℕ)) fun _ => (0, 1)) d).1 +
      (Finsupp.weight (Sum.elim (fun _ => ((1, 0) : ℕ × ℕ)) fun _ => (0, 1)) d).2 = Finsupp.degree d := by
    intro d
    induction d using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => simp only [map_add, Prod.fst_add, Prod.snd_add]; omega
    | single v k => rcases v with j | j <;> simp [Finsupp.weight_single]
  refine (Finsupp.finite_of_degree_le (δ + δ)).subset fun d hd => ?_
  have h1 := h d
  have h2 : Finsupp.weight (Sum.elim (fun _ => ((1, 0) : ℕ × ℕ)) fun _ => (0, 1)) d = (δ, δ) := hd
  rw [h2] at h1
  exact h1.ge

theorem norm_algebraMap_padicAlgCl₃ (a : PadicAlgCl p) : ‖algebraMap (PadicAlgCl p) ℂ_[p] a‖ = ‖a‖ := PadicComplex.norm_extends p a

end
end AbsoluteGrothendieck.LevelTower.Yy
