import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part04
import AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Jets.AdditiveOnSubgroup
import AnabelianGeometry.ProPGrothendieckConjecture.IwasawaAlgebraRigidity.TwistedRanks.LimitCharacter
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.ConjugationCosetSums

noncomputable section
namespace ProPGrothendieck.CurveTowers.F
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentDistributions.MM AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.H2 AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ Multiplicative
variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G]
theorem isHom_top_toAdd_of_continuous {e : G →* Multiplicative ℤ_[p]} (c : Continuous e) : IsHom p ⊤ fun d => (e d).toAdd :=
  ⟨(continuous_toAdd.comp c).continuousOn, fun x _ y _ => congrArg toAdd (map_mul e x y)⟩
variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
theorem form_conjNormal_comp_eq {g h : ℕ} {A B : Fin g → (⊤ : Subgroup G)} (S : SurfSys p ⊤ g A B) {N : Subgroup G} [N.Normal] [N.FiniteIndex] {a b : Fin h → N} (S' : SurfSys p N h a b)
    (e : ∀ l l', IsHom p ⊤ l → IsHom p ⊤ l' → SecondMomentModules.om p a b l l' = N.index * SecondMomentModules.om p A B l l') (q : G) {l m : G → ℤ_[p]} (hl : IsHom p N l) (hm : IsHom p N m) :
    SecondMomentModules.om p (MulAut.conjNormal q ∘ a) (MulAut.conjNormal q ∘ b) l m = SecondMomentModules.om p a b l m := by
  obtain ⟨l0, m0, hl0, hm0, h1⟩ := h2_dual_pair p S
  obtain ⟨z, hz⟩ := surfaceForm_proportional p G N _ _ a b (MulAut.conjNormal q ∘ a) (MulAut.conjNormal q ∘ b) S' (by
    have := congrArg (MulAut.conjNormal q : MulAut N) S'.2.1
    rw [map_list_prod, List.map_ofFn, map_one] at this
    simpa only [Function.comp_def, map_mul, map_inv] using this)
  have k := hz _ _ (h2_hom_restrict p hl0) (h2_hom_restrict p hm0)
  have k2 : SecondMomentModules.om p (MulAut.conjNormal q ∘ a) (MulAut.conjNormal q ∘ b) l0 m0 = SecondMomentModules.om p a b l0 m0 := by
    simp [SecondMomentModules.om, IR.additive_on_subgroup_conj_eq hl0.2, IR.additive_on_subgroup_conj_eq hm0.2]
  rw [k2, e _ _ hl0 hm0, h1, mul_one] at k
  obtain rfl : z = 1 := (mul_eq_right₀ (Nat.cast_ne_zero.2 Subgroup.FiniteIndex.index_ne_zero)).1 k.symm
  rw [hz l m hl hm, one_mul]
omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
end ProPGrothendieck.CurveTowers.F
