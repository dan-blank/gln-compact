import AnabelianGeometry.HilbertianFields.Statement
set_option autoImplicit false
namespace HilbertianFields
open MulAction

def IsTiedToConjugates (G : Type) {E : Type} [Group G] [MulAction G E] (M : Set E) : Prop := ∃ S L : Finset E, (∀ y ∈ S, y ∈ M) ∧
  ∀ x ∈ M, ∀ a : G, (∀ y ∈ L, a • y = y) → (∀ c : G, (∃ y ∈ S, c • y ≠ y) → a • c • x = c • x) → a • x = x
def MovesSomePoint {G E : Type} [Group G] [MulAction G E] (B : Subgroup G) (M : Set E) : Prop := ∃ b ∈ B, ∃ x ∈ M, b • x ≠ x
def HilbertianOfTied : Prop := ∀ (K E : Type) [Field K] [Field E] [Algebra K E] [Normal K E] (M : IntermediateField K E),
  Hilbertian K → IsTiedToConjugates Gal(E/K) (M : Set E) → Hilbertian M
def HilbertianOfRingEquiv : Prop := ∀ (K K' : Type) [Field K] [Field K'], Nonempty (K ≃+* K') → Hilbertian K → Hilbertian K'
def HilbertianOfTiedRange : Prop := ∀ (K M E : Type) [Field K] [Field M] [Field E] [Algebra K M] [Algebra M E] [Algebra K E] [IsScalarTower K M E]
  [Normal K E], Hilbertian K → IsTiedToConjugates Gal(E/K) (Set.range (algebraMap M E)) → Hilbertian M
theorem hilbertianOfTied_of_tiedConjugatesCriterion (h : TiedConjugatesCriterion) : HilbertianOfTied := fun K E _ _ _ _ M hK ⟨S, L, hS, hT⟩ =>
  h K E M S hK hS fun _ => ⟨L, fun x hx _ a => hT x hx a⟩
theorem isTiedToConjugates_of_not_movesSomePoint {G E : Type} [Group G] [MulAction G E] (M : Set E) (h : ¬ MovesSomePoint (⊤ : Subgroup G) M) : IsTiedToConjugates G M :=
  ⟨∅, ∅, by simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true], fun x hx a _ _ => by_contra fun n => h ⟨a, trivial, x, hx, n⟩⟩

end HilbertianFields
