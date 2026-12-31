import Mathlib

open Polynomial NumberField IsDedekindDomain

namespace ReciprocityAllWeights.GaloisAwayFromEll

theorem finite_of_notMem {F : Type} [Field F] [NumberField F] {S : Finset (HeightOneSpectrum (𝓞 F))} {Q : Ideal (𝓞 (AlgebraicClosure F)) → Prop}
    (h : ∀ 𝔭 ∉ S, ∀ 𝔓 : Ideal (𝓞 (AlgebraicClosure F)), 𝔓.IsMaximal → 𝔓.LiesOver 𝔭.asIdeal → ¬Q 𝔓) :
    {𝔭 : Ideal (𝓞 F) | ∃ 𝔓 : Ideal (𝓞 (AlgebraicClosure F)), 𝔓.IsMaximal ∧ 𝔓.LiesOver 𝔭 ∧ Q 𝔓}.Finite := by
  refine ((S.finite_toSet.image HeightOneSpectrum.asIdeal).insert ⊥).subset ?_
  rintro 𝔭 ⟨𝔓, max, lies, k⟩
  refine or_iff_not_imp_left.2 fun ne => ⟨⟨𝔭, lies.over ▸ Ideal.comap_isPrime _ 𝔓, ne⟩, by_contra fun no => h _ no 𝔓 max lies k, rfl⟩

end ReciprocityAllWeights.GaloisAwayFromEll
