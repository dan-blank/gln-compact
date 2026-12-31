import ArtinConjecture.AllFieldsProofs.RankInduction.EquationCountObstructions.AllowedMatrices
import ArtinConjecture.AllFields.GaloisPoints.GeneratorsRelations.Cohomology
import ArtinConjecture.AllFields.GaloisPoints.GeneratorsRelations.LocalAbelianLifts
import ArtinConjecture.AllFieldsProofs.RankInduction.LocalPresentation.GeneratorValues
import ArtinConjecture.AllFieldsProofs.RankInduction.ErasingExistence.EquationCount

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.LocalCocycleObstruction
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA IsLocalRing ArtinAllFieldsProofs.ErasingSubstitution ArtinAllFieldsProofs.LocalErasingSmoothness ArtinAllFieldsProofs.ErasingExistenceDerivation Filter
open scoped ArtinAllFields.Gal.Pres

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {O : Type} [CommRing O] [IsScal p O]
  {B B₀ : Type} [CommRing B] [CommRing B₀]

variable (O) in
def Holds [Algebra O B] (𝔠 : Cond F) (P : Loc F n B) : Prop := ∀ r, 𝔠.Eqn O P r → r = 0

theorem holds_iff [Algebra O B] {𝔠 : Cond F} (f : 𝕃 O F n →ₐ[O] B) :
    Holds O 𝔠 ((uL O F n).map f) ↔ 𝔠.ideal O (uL O F n) ≤ RingHom.ker f := by
  rw [← Ideal.map_eq_bot_iff_le_ker, Cond.map_ideal, Cond.ideal, Ideal.span_eq_bot]; rfl

theorem Holds.map [Algebra O B] [Algebra O B₀] {𝔠 : Cond F} {P : Loc F n B} (h : Holds O 𝔠 P) (f : B →ₐ[O] B₀) :
    Holds O 𝔠 (P.map f) := by
  have e : 𝔠.ideal O P = ⊥ := Ideal.span_eq_bot.2 h
  have := 𝔠.map_ideal P f
  rw [e, Ideal.map_bot] at this
  exact Ideal.span_eq_bot.1 this.symm

theorem Holds.pat [Algebra O B] {𝔠 : Cond F} {P : Loc F n B} (h : Holds O 𝔠 P) (o : ∀ v ∈ 𝔠.tie, Odd n) (v g) :
    IsAllowedMatrix (up v.1) (𝔠.cut v) (v ∈ 𝔠.tie) (P.c v g).y :=
  ⟨fun i k a => h _ (.tri v g i k a), fun i k a => h _ (.cut v g i k a), fun t i k a => h _ (.half v g i k t a),
    fun t => (swap_invariant_iff_halves_eq (o v t) fun i k a => h _ (.half v g i k t a)).2 fun i k => sub_eq_zero.1 (h _ (.tie v g i k t))⟩

end ArtinAllFieldsProofs.LocalCocycleObstruction
