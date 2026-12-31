import GaussianModel.LanglandsGroup.AutomorphicForms.GL3.InducedAndTwistedAdjoint
import GaussianModel.SteinbergRankThree.Automorphic.GL3.Motives.Main

namespace LanglandsGroupTheory.RankThree
open GaussianFoundations GaussianFoundations.Integers Filter RayClassTheory Automorphic SteinbergRankThree.Full
open Maass.Legs hiding Splits

variable {L : Lin} [World L] {Θ : Integers.Theta L} {Y Z : Flow} {N : Cover Θ Z} {F : Type} [Field F] [NumberField F]

variable (Θ) in
def Belongs {G : Type} [Group G] [TopologicalSpace G] (Fr : ℕ → G) : Prop := ∀ ⦃d f⦄ ⦃γ : ℕ → Multiset ℂ⦄, IsChar d f →
  (∀ᶠ p : Nat.Primes in cofinite, ∀ j : ℕ, f (Fr p ^ j) = ((γ p).map (· ^ j)).sum) → Represents Θ fun v : Place ℚ => γ (pnorm v)

variable [Sheaves L] [Places L] [Integers.Large L] {div : Place F → L.Div} {β : Place ℚ → Multiset ℂ} (labels : Represents Θ β)
include labels

theorem belongs {K : Cover Θ Y} {𝒢} (c : SteinbergRankThree.Full.Carries K 𝒢) : Belongs Θ 𝒢.frob := fun d f γ ⟨σ, k, u, e⟩ roots => by
  let ρ : Y →ₜ* Matrix.unitaryGroup (Fin d) ℂ := ⟨σ.codRestrict _ u, k.subtype_mk _⟩
  obtain ⟨_, _, q, τ, lie, -, factor⟩ := LanglandsGroupTheory.exists_factor K ρ Motives.Local.noSmall_unitary
  refine represents_rat (N := K) labels ρ ?_
  filter_upwards [roots, Integers.exists_of_likely ((likely_isFrobenius K).and (c.isConj q lie))] with p roots ⟨v, ⟨⟨z, per, pos⟩, frob⟩, conj⟩
  have : IsConj (ρ (𝒢.frob p)) (ρ z) := factor z ▸ factor _ ▸ τ.toMonoidHom.map_isConj (conj z per pos)
  exact ⟨z, frob z per pos, charpoly_of_isConj this ▸ roots_of_traces (A := σ (𝒢.frob p)) fun j => by rw [← map_pow, e, roots]⟩

variable (P : RayClassTheory.Part div N) (fields : HasNumberFields Θ) (codes : ∀ n ≠ 0, Nonempty (IdeleCode div n))
include fields codes

end LanglandsGroupTheory.RankThree
