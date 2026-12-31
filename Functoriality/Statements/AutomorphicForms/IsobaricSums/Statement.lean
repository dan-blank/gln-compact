import Functoriality.Statements.Statements.AutomorphicRepresentations.Defs
open NumberField IsDedekindDomain Matrix Complex Filter
open scoped Classical
noncomputable section
namespace IsobaricSumTheory
open RamanujanSelberg AutomorphicRepresentation
variable {F : Type} [Field F] [NumberField F] {n : ℕ}
def InfAlong (π : AutomorphicRepresentation.Rep F n) {𝕜 : Type} [RCLike 𝕜] (j : GL (Fin n) 𝕜 →* G F n) (l : Multiset ℂ) : Prop :=
  l.card = n ∧ ∀ u, ∀ φ ∈ π.V, capelli j u φ - (l.map (u + ·)).prod • φ ∈ π.W
def HasInfinitesimalCharacterAt (π : AutomorphicRepresentation.Rep F n) (τ : F →+* ℂ) (l : Multiset ℂ) : Prop :=
  (∀ e : (InfinitePlace.mk τ).Completion ≃+* ℝ, InfAlong π (infinitePlaceEmbedding _ e) l) ∧
  ∀ e : (InfinitePlace.mk τ).Completion ≃+* ℂ, Continuous e → (∀ x : F, e (algebraMap F _ x) = τ x) →
    InfAlong π (infinitePlaceEmbedding _ e) l
def InfConst : Prop := ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (m : Fin r → ℕ) (σ : ∀ i, AutomorphicRepresentation.Rep F (m i))
  (P : AutomorphicRepresentation.Rep F (∑ i, m i)), (∀ i, (σ i).Cuspidal) → P.Constituent σ →
  ∀ τ (l : Fin r → Multiset ℂ), (∀ i, HasInfinitesimalCharacterAt (σ i) τ (l i)) → HasInfinitesimalCharacterAt P τ (∑ i, l i)
def Realises (S : RealIsobaricSum F) (P : AutomorphicRepresentation.Rep F S.rank) : Prop :=
  (∃ σ : ∀ i, AutomorphicRepresentation.Rep F (S.f i).n, P.Constituent σ ∧ ∀ i, (σ i).Cuspidal ∧ (σ i).HasCentralExponent₃ (S.x i) ∧
    (∀ v a, Sat v (S.f i).φ a → (σ i).HasSatakeParameters v (a.map fun z : ℂ => z * (q v ^ (-S.x i) : ℝ))) ∧
    ∀ τ l, HasInfinitesimalCharacter τ (S.f i).φ l → HasInfinitesimalCharacterAt (σ i) τ (l.map fun z : ℂ => z + S.x i)) ∧
  (∀ v a, S.HasIsobaricSatakeParameters v a → P.HasSatakeParameters v a) ∧ ∀ τ l, S.HasIsobaricInfinitesimalCharacter τ l → HasInfinitesimalCharacterAt P τ l
def IsobaricSumAutomorphic : Prop := ∀ (F : Type) [Field F] [NumberField F] (S : RealIsobaricSum F), ∃ P, Realises S P
end IsobaricSumTheory
end
