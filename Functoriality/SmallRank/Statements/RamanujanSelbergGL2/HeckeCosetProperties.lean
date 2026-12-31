import Functoriality.SmallRank.Statements.RamanujanSelbergGL2.ModerateGrowth
open NumberField IsDedekindDomain Matrix
noncomputable section
namespace GT
def HeckeCosetRepresentatives : Prop := ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)),
  (∃ ϖ : (v.adicCompletion F)ˣ, Valued.v ϖ.val = WithZero.exp (-1 : ℤ)) ∧
  ∀ ϖ : (v.adicCompletion F)ˣ, Valued.v ϖ.val = WithZero.exp (-1 : ℤ) →
    let K := (GeneralLinearGroup.map (n := Fin 2) (v.adicCompletionIntegers F).subtype).range
    let r : Option (𝓞 F ⧸ v.asIdeal) → GL (Fin 2) (v.adicCompletion F) := fun i =>
      i.elim (diag 1 ϖ) fun b => n (algebraMap (𝓞 F) _ b.out) * diag ϖ 1
    ∀ g, ((∃ k ∈ K, ∃ k' ∈ K, g = k * diag ϖ 1 * k') ↔ ∃ i, (r i)⁻¹ * g ∈ K) ∧
      ∀ i j, (r i)⁻¹ * r j ∈ K → i = j
end GT
