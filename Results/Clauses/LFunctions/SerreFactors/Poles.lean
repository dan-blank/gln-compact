import Results.Clauses.LFunctions.SerreFactors.UnitaryTwist
import Results.Clauses.LFunctions.SerreFactors.PolesStatement
import Results.Clauses.AutomorphicForms.IsobaricReciprocity.AlmostEverywhereMatching

set_option autoImplicit false

open NumberField Filter Matrix

namespace MainClauses.ArithmeticGeometry.Factor

theorem polesOfExact (away : St_away) (inv : St_involution) (E : St_embeddings) (one : St_unique) (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (root : LocalLanglandsTheory.RootNumber)
    (grand : GrandRiemannWithPoles) (tate : PolesOfGaloisRepresentations) : SerrePolesOfExact := fun F _ ℓ _ σ r R ρ A w h cont alg k => by
  obtain ⟨m, eq, odd, even, -⟩ := (tate F ℓ σ r ρ A cont alg k).2 w
  obtain ⟨D, -, -, k, done⟩ := exists_factors away inv E S root h
  replace k := k ℓ σ R h
  have same (D') (k' : IsSerreFactors σ R D' w) : D' = D := (one F ℓ σ r R D' D w w k' k).2 rfl
  obtain ⟨C, η, Λ, a, b⟩ := (grand F _ (unit h)).1
  rw [show poles (twist A w) = _ from eq] at a
  exact ⟨m, ⟨odd, even⟩, ⟨D, k, same⟩, fun D' k' => same D' k' ▸ ⟨C, η, _, done _ C η Λ a b⟩⟩

end MainClauses.ArithmeticGeometry.Factor
