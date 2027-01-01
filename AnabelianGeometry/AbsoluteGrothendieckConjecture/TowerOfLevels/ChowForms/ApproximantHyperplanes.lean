import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.ChowForms.ChowFormSplitting
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.ChowForms.GaussFieldIndependence
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.VisibleTransport.TransportedVisibility
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.Classes.ClassesAtPoint02
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.Classes.Clusters02
import AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.Classes.WeightOneLiftBound

namespace AbsoluteGrothendieck.LevelTower.Yy
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable {X : Ctx p} {A : Arith X}

theorem supp_const_mul₂ {n : ℕ} {Ω : Type} [Field Ω] [Algebra ℂ_[p] Ω] (Ch : BigradedPolynomial p n) (c : Ω) (hc : c ≠ 0)
    (y : Fin n → Ω) (h : Supp p Ch y) : Supp p Ch fun j => c * y j := by
  have h1 : ∀ t : Fin n → Ω, ∑ i, t i * (c * y i) = 0 → ∑ i, t i * y i = 0 := fun t ht => by
    apply mul_left_cancel₀ hc
    rw [mul_zero, ← ht, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  exact fun t w ht hw => h t w (h1 t ht) (h1 w hw)

theorem vis_const_mul₂ {M : L0.Mod X} (z : Pt M) (c : z.G.CC) (hc : c ≠ 0) (y : Fin (M.d + 1) → z.G.CC)
    (h : z.IsVisible₂ y) : z.IsVisible₂ fun j => c * y j := by
  have h1 : ∀ x, z.HasBlockPointAt x (fun j => c * y j) ↔ z.HasBlockPointAt x y := fun x => and_congr_right fun _ => forall_congr' fun k =>
    ⟨fun ⟨la, h⟩ => ⟨la * c, fun j => by rw [h j, mul_assoc]⟩,
      fun ⟨la, h⟩ => ⟨la * c⁻¹, fun j => by rw [h j]; field_simp⟩⟩
  obtain ⟨h0, XX, h2, h3⟩ := h
  refine ⟨fun h4 => h0 (funext fun j => (mul_eq_zero.1 (congrFun h4 j)).resolve_left hc), XX, h2, ?_⟩
  have h5 : z.etaAt XX (fun j => c * y j) = z.etaAt XX y := by
    have h6 : (fun x => z.HasBlockPointAt x fun j => c * y j) = fun x => z.HasBlockPointAt x y := funext fun x => propext (h1 x)
    exact congrArg (fun P : z.G.CC → Prop => fun i k => ∑ x ∈ @Finset.filter _ P (fun _ => Classical.propDecidable _) XX,
      (z.m x : z.G.CC) * z.eta x i k) h6
  rwa [h5]

end
end AbsoluteGrothendieck.LevelTower.Yy
