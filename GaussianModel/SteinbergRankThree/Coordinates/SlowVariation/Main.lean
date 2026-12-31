import GaussianModel.SteinbergRankThree.Coordinates.SlowVariation.Rescaling

noncomputable section

namespace SteinbergRankThree.Coordinates
open Filter Topology GaussianFoundations GaussianFoundations.Galois Maass Half

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [Complete K] [AdicAction σ K] {P J : Type} [Leaf P] [Finite J] {𝕜 : Coef} {Z : P → Hs}

variable [IsRich K] (p : Pattern K)

theorem Pattern.isSlow_value {ζ : P → Fin 3 → Cl} (hZ : IsFn 𝕜 Z) (hζ : IsFn 𝕜 ζ) : IsSlow fun x => p.value (Z x) (ζ x) := by
  intro T t ρ ε pos
  obtain ⟨_, _, -, h⟩ := p.exists_formulas hZ hζ ρ pos p.in_top
  obtain ⟨F, d, -, -, l, -⟩ := h 0 T t
  exact ⟨F, d, by simpa using l⟩

theorem Pattern.isSlow : IsSlow fun y : Hs × (Fin 3 → Cl) => p.value y.1 y.2 := p.isSlow_value (𝕜 := ⊥) isFn_fst isFn_snd

theorem Pattern.isSlow_coord (g) : IsSlow (p.coord g) := (p.translate g).isSlow_value (𝕜 := ⊥) isFn_id (isFn_pi fun _ => isFn_zero)

end SteinbergRankThree.Coordinates
