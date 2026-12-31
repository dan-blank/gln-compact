import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part02.Part09
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part02.Part10
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part20
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part12
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part12
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part06
import AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasEighteen.Part02
import AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.CharacterExtension
import AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Curves.ConstantExtension
import AnabelianGeometry.ProPGrothendieckConjecture.NumberFieldCase.AbsoluteForm.CharacterNormalisedAtPlace

noncomputable section
namespace ProPGrothendieck.CurveTowers.C
open Filter Topology IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.O ProPGrothendieck.CurveTowers.R AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open AbsoluteGrothendieck.L0 (Qb)
theorem c4_op {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {N : Subfield F} [IsGalois N F] {B₀ : Finset F} (hN : N = Subfield.closure (B₀ ∪ Set.range fun c : ℚ_[p] => algebraMap (Qb p) _ (algebraMap _ _ c)))
    {A : Set F} (fA : A.Finite) (b : (F ≃ₐ[N] F) →* padicAbsGaloisGroup p) (bc : Continuous b) (hb : ∀ γ z, algebraMap _ F (b γ z) = γ (algebraMap _ F z)) :
    ∃ K' : IntermediateField ℚ_[p] (Qb p), FiniteDimensional ℚ_[p] K' ∧ K'.fixingSubgroup ≤ (adjoin N A).fixingSubgroup.map b := by
  have cA := InfiniteGalois.fixingSubgroup_isClosed (adjoin N A)
  let _ : Algebra ℚ_[p] F := ((algebraMap (Qb p) F).comp (algebraMap ℚ_[p] (Qb p))).toAlgebra
  have : IsScalarTower ℚ_[p] (Qb p) F := .of_algebraMap_eq fun _ => rfl
  obtain ⟨K', -, _, k⟩ := NumberFieldCase₂.W.exists_finiteDimensional_algebraic_subfield_of_fg (fg_adjoin_of_finite (F := ℚ_[p]) (B₀.finite_toSet.union fA))
  obtain ⟨J, hJ⟩ : ∃ J : Qb p →ₐ[ℚ_[p]] F, ∀ z, J z = algebraMap _ F z := ⟨IsScalarTower.toAlgHom ℚ_[p] (Qb p) F, fun _ => rfl⟩
  have l1 : N ≤ (adjoin ℚ_[p] ((B₀ : Set F) ∪ A)).toSubfield := by
    rw [hN, Subfield.closure_le]
    rintro _ (m | ⟨c, rfl⟩)
    · exact subset_adjoin ℚ_[p] _ (.inl m)
    · exact IntermediateField.algebraMap_mem (adjoin ℚ_[p] ((B₀ : Set F) ∪ A)) c
  have l2 : ∀ a ∈ adjoin N A, a ∈ adjoin ℚ_[p] ((B₀ : Set F) ∪ A) := fun a m => by
    induction m using adjoin_induction with
    | mem a m => exact subset_adjoin ℚ_[p] _ (.inr m)
    | algebraMap c => exact l1 c.2
    | add _ _ _ _ s t => exact add_mem s t
    | inv _ _ s => exact inv_mem s
    | mul _ _ _ _ s t => exact mul_mem s t
  have l3 : fixedField ((adjoin N A).fixingSubgroup.map b) ≤ K'.comap J := fun z m => by
    refine k (J z) (l2 _ ?_) ((Algebra.IsAlgebraic.isAlgebraic z).algHom J)
    rw [← InfiniteGalois.fixedField_fixingSubgroup (adjoin N A), mem_fixedField_iff]
    intro s o
    rw [hJ, ← hb, (mem_fixedField_iff _ _).1 m _ ⟨s, o, rfl⟩]
  have l4 := InfiniteGalois.fixingSubgroup_fixedField ⟨(adjoin N A).fixingSubgroup.map b, (cA.isCompact.image bc).isClosed⟩
  let f : K'.comap J →ₗ[ℚ_[p]] K' := ⟨⟨fun z => ⟨J z, z.2⟩, fun y z => Subtype.ext (map_add J y.1 z.1)⟩, fun c z => Subtype.ext (map_smul J c z.1)⟩
  exact ⟨K'.comap J, .of_injective f fun y z e => Subtype.ext (J.injective (congrArg Subtype.val e)), (fixingSubgroup_le l3).trans l4.le⟩
theorem c4_ad {F : Type} [Field F] {v : AbsoluteValue F ℝ} (na : IsNonarchimedean v) {a b : F} (h : v a < 1) (k : v b < 1) : v (a - b) < 1 := by
  rw [sub_eq_add_neg]; exact (na _ _).trans_lt (max_lt h (by simpa using k))
end ProPGrothendieck.CurveTowers.C
