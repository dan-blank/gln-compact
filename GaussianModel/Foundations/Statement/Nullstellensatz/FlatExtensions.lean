import GaussianModel.Foundations.Statement.Nullstellensatz.GaloisSymmetry

namespace GaussianFoundations.Nullstellensatz
open Galois Set

def FlatFamilyProperties : Prop := ∀ (K : Lin) [Tensor K] [Complete K], Rich K → ∀ E : Extension K,
  (∀ V (B : Family V E.Ω) (S : Set Site), S.Countable → (∀ n a, On S (B n a)) →
    typeOver E.j B ∈ closure {τ | ∃ (F : Extension K) (C : Family V F.Ω), (∀ n a, On S (C n a)) ∧ Flat F.j C ∧ typeOver F.j C = τ} → Flat E.j B) ∧
  (∀ V (B : Family V E.Ω), Flat E.j B ∧ E.j.range.Swaps (⨆ n, ⨆ a, .single (B n a)) ↔
    ∃ (F : Extension K) (σ : SitedFieldEmbedding F.Ω E.Ω), σ.comp F.j = E.j ∧ F.IsFlat ∧ ∀ n a, σ.range (B n a)) ∧
  ∀ F : Extension E.Ω, (FlatExt E.j → FlatExt F.j → FlatExt (F.j.comp E.j)) ∧ (E.IsFlat → F.IsFlat → Extension.IsFlat ⟨F.Ω, F.j.comp E.j⟩) ∧
    ((F.j.comp E.j).range.IsGalois → E.IsFlat)

end GaussianFoundations.Nullstellensatz
