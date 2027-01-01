import AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.Levels.CuspConjugation
import AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.GaussFields.GaussPointClasses

open AbsoluteGrothendieck.L0 (CtxAtEveryPrime)



namespace AbsoluteGrothendieck.CrossedProductExtension.W77.Tw
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CrossedProductExtension.L0
  AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers AbsoluteGrothendieck.CrossedProductExtension.W77 Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem tw_a_mem_atEveryPrime {T : Pre0AtEveryPrime A} {d : X.F} (hd : d ∈ T.D) (u : T.KK) :
    T.a d u = T.act ⟨_, (hd : CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl d ∈ T.E)⟩ u := by
  simp only [Pre0AtEveryPrime.a, dif_pos (show CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl d ∈ T.E from hd)]

end

end AbsoluteGrothendieck.CrossedProductExtension.W77.Tw



namespace AbsoluteGrothendieck.CrossedProductExtension.W77.Tw
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CrossedProductExtension.L0
  AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers AbsoluteGrothendieck.CrossedProductExtension.W77 Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem tw_fix_fin_atEveryPrime (T : Pre0AtEveryPrime A) (S : Set T.KK) (hS : S.Finite) :
    ∃ (N : Subgroup X.F) (U : Subgroup (padicAbsGaloisGroup p)), IsOpen (N : Set X.F) ∧ IsOpen (U : Set (padicAbsGaloisGroup p)) ∧
      ∀ e : T.E, (e : GroupCrossedProductAtEveryPrime A).left ∈ N → glAtEveryPrime (e : GroupCrossedProductAtEveryPrime A) ∈ U → ∀ z ∈ S, T.act e z = z := by
  induction S, hS using Set.Finite.induction_on with
  | empty => exact ⟨⊤, ⊤, by simp, by simp, fun _ _ _ z hz => hz.elim⟩
  | @insert z S _ _ ih =>
    obtain ⟨N, U, hN, hU, h⟩ := ih
    obtain ⟨N', U', hN', hU', h'⟩ := T.cont z
    refine ⟨N ⊓ N', U ⊓ U', hN.inter hN', hU.inter hU', fun e h1 h2 w hw => ?_⟩
    rcases hw with rfl | hw
    · exact h' e h1.2 h2.2
    · exact h e h1.1 h2.1 w hw

end

end AbsoluteGrothendieck.CrossedProductExtension.W77.Tw



namespace AbsoluteGrothendieck.CrossedProductExtension.W77.Tw
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CrossedProductExtension.L0
  AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers AbsoluteGrothendieck.CrossedProductExtension.W77 Filter Topology Matrix

noncomputable section
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

def semidirectConjHomAtEveryPrime (e : GroupCrossedProductAtEveryPrime A) : X.F →* X.F := (MulAut.conj e.left).toMonoidHom.comp (A.ρ1 e.right).toMonoidHom

theorem inl_semidirectConjHom₉_atEveryPrime (e : GroupCrossedProductAtEveryPrime A) (v : X.F) :
    (CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl (semidirectConjHomAtEveryPrime e v) : GroupCrossedProductAtEveryPrime A) = e * CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl v * e⁻¹ := by
  rw [CrossedProductTowers.GroupCrossedProductAtEveryPrime.conj_inl]; rfl

theorem semidirectConjHom_mem_stabiliser_atEveryPrime (T : Pre0AtEveryPrime A) (O : Place (Qb p) T.KK) (e : T.E) (he : ∀ z, z ∈ O.1 ↔ T.act e z ∈ O.1)
    {d : X.F} (hd : T.SendsPlaceTo d O O) : T.SendsPlaceTo (semidirectConjHomAtEveryPrime (e : GroupCrossedProductAtEveryPrime A) d) O O := by
  have hE : CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl d ∈ T.E := hd.1
  have hD : semidirectConjHomAtEveryPrime (e : GroupCrossedProductAtEveryPrime A) d ∈ T.D := by
    change CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl _ ∈ T.E
    rw [inl_semidirectConjHom₉_atEveryPrime]; exact T.E.mul_mem (T.E.mul_mem e.2 hE) (T.E.inv_mem e.2)
  refine ⟨hD, fun z => ?_⟩
  have h1 : (⟨_, (hD : CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl _ ∈ T.E)⟩ : T.E) = e * ⟨_, hE⟩ * e⁻¹ := Subtype.ext (inl_semidirectConjHom₉_atEveryPrime _ _)
  rw [tw_a_mem_atEveryPrime hD, h1, map_mul, map_mul]
  change _ ↔ T.act e (T.act ⟨_, hE⟩ (T.act e⁻¹ z)) ∈ O.1
  rw [← he, ← tw_a_mem_atEveryPrime hd.1, ← hd.2, he (T.act e⁻¹ z), map_inv]
  simp

end

end AbsoluteGrothendieck.CrossedProductExtension.W77.Tw
