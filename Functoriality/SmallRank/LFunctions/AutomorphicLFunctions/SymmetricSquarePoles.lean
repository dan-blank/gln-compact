import Functoriality.SmallRank.GaloisRepresentations.Automorphy.AutomorphicInduction
import Functoriality.SmallRank.Statements.AutomorphicRepresentations.PadicHodgeTheory
import Functoriality.SmallRank.GaloisRepresentations.Basics.SatakeClasses
import Functoriality.SmallRank.AutomorphicForms.SymmetricPowerDeduction.ParameterAlgebra
import Functoriality.SmallRank.LFunctions.AutomorphicLFunctions.AlgebraicProperties
section
open NumberField IsDedekindDomain Matrix Filter
open scoped Pointwise Classical
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepresentationsGL.SymmetricSquarePoles
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory SymmetricPowerDeduction.Loc
variable {k k' : Fld} [NumberField k] [NumberField k'] {n m d : ℕ}
theorem cont_of {χ : Gal k →* ℂˣ} {N : Fld} (hN : ∀ g : Gal k, (g : G) ∈ Gal N → χ g = 1)
    [FiniteDimensional ℚ N] : Continuous χ :=
  continuous_of_continuousAt_one χ (continuousAt_const.congr (f := fun _ => 1) (by
    filter_upwards [((isOpen_Gal N).preimage continuous_subtype_val).mem_nhds (one_mem (Gal N))] with g hg
    exact (hN g hg).symm))
variable (W : WeilGroupTheorems) (B : Bas) (G' : GlobalGLTheorems)
include B G'
include W
omit B G' in
theorem artinCharacter_local_reciprocity {χ : Gal k →* ℂˣ} {η : Hecke k} (c : Continuous χ) (a : IsArt χ η) {P} (hP)
    (w : (ptk k P hP).W) : η.χ (localIdeleEmbedding₂ _ (weilReciprocityMap (ptk k P hP) w)) = χ ⟨w, ((weil.le _).2 w.2).2⟩ := by
  rw [a]
  exact (W.hecke.spec k _ χ c).2.2.2 _ P hP (ptk k P hP).ov w _ _ rfl
    ⟨rfl, ev_update_self _ _ _, fun w hw => ev_update_ne hw _ _⟩
omit W B G' in
theorem CycExt.pw {s σ η} (C : CycExt k k' d s σ η) : ∀ g ∈ Gal k, g ^ d ∈ Gal k' := fun g hg => by
  obtain ⟨ξ, h, -⟩ := C.hom
  refine (h (⟨g, hg⟩ ^ d)).1 ?_
  rw [map_pow, ← ofAdd_toAdd (ξ _), ← ofAdd_nsmul]; simp
omit W B G' in
theorem CycExt.tr {s σ η} (C : CycExt k k' d s σ η) {a} (ha : a ∈ Gal k) : GaloisRepresentationBasics.Tr a k' k' := by
  obtain ⟨ξ, h, -⟩ := C.hom
  have key : ∀ a ∈ Gal k, ∀ g ∈ Gal k', a * g * a⁻¹ ∈ Gal k' := fun a ha g hg =>
    (h ⟨_, mul_mem (mul_mem ha (gal_anti C.le hg)) (inv_mem ha)⟩).1 (by
      rw [show (⟨a * g * a⁻¹, _⟩ : Gal k) = ⟨a, ha⟩ * ⟨g, gal_anti C.le hg⟩ * ⟨a, ha⟩⁻¹ from Subtype.ext rfl, map_mul, map_mul, (h ⟨g, gal_anti C.le hg⟩).2 hg, map_inv, mul_one, mul_inv_cancel])
  exact fun g => ⟨key a ha g, fun c => by simpa [mul_assoc] using key _ (inv_mem ha) _ c⟩
end AutomorphicRepresentationsGL.SymmetricSquarePoles
end
end
