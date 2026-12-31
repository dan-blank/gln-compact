import AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.MarkedExtensions.GeneratorsAtInfinity
import Mathlib.GroupTheory.RegularWreathProduct
import AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.DecompositionGroups.EmbeddingImage
import AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Main
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.FundamentalGroup.ConstantExtension
import AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.MarkingStatement

namespace AbsoluteGrothendieck.PuncturedLineGroup.LineFundamentalGroup
open AbsoluteGrothendieck.LocalLinesDensityOne AbsoluteGrothendieck.LocalLinesDensityOne.In AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia AbsoluteGrothendieck.GenusZeroProLGluing AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section
set_option synthInstance.maxHeartbeats 200000

theorem canonicalGeneratorTuple_of_complex (h1 : ComplexCanonicalGeneratorTuple) (h4 : Trans_Cut) (h5 : Res_Cut) : CanonicalGeneratorTuple := by
  intro k _ _ Ω _ _ _ _ _ m y ζ hk hy hζ
  choose ε hε using fun M : ℕ+ => exists_constantsEmbedding_eq (K := k) (isAlgebraic_of_pow_eq_one₂ (K := k) M.pos (hζ.1 M).pow_eq_one)
  obtain rfl : (fun M : ℕ+ => rsι (K := k) (Ω := Ω) (ε M)) = ζ := funext hε
  have inj := (rsι (K := k) (Ω := Ω)).injective
  obtain ⟨j, hj⟩ := h4 k ε hk ⟨fun M => (hζ.1 M).of_map_of_injective inj, fun M N => inj (by
    rw [map_pow]; exact hζ.2 M N)⟩
  let _ : Algebra k ℂ := (j.comp (algebraMap k (Kb k))).toAlgebra
  let Ω' := AlgebraicClosure (RatFunc ℂ)
  obtain ⟨J, res, h, h'⟩ := h5 k Ω (rsι (K := k) (Ω := Ω)) ℂ Ω' ((algebraMap ℂ Ω').comp j) (fun c => constantsEmbedding_algebraMap c)
    (fun c => rfl)
  obtain ⟨ν, h2, h3⟩ := h1 Ω' m (fun c : Fin m => algebraMap k ℂ (y c)) ((algebraMap k ℂ).injective.comp hy)
  have e : (fun M : ℕ+ => algebraMap ℂ Ω' (eC M)) = fun M : ℕ+ => (algebraMap ℂ Ω').comp j (ε M) :=
    funext fun M => by rw [RingHom.comp_apply, hj]
  rw [e] at h3
  exact ⟨_, tup_asR_of_constant_extension h h' h2, fun c => h'.can ε _ _ (h3.1 c), h'.canI ε _ h3.2⟩

theorem markingForAllRootSystems_of_canonicalGeneratorTuple (hC : Cnt_Cut) (hT : GeneratorsAndQuotients) (hN : CanonicalGeneratorTuple) : MarkingProperty := by
  intro K _ _ Ω _ _ _ _ _ m y F _ _ _ _ _ _ π ζ hK hy hG hζ
  obtain ⟨ν, h2, h3⟩ := hN K Ω m y ζ hK hy hζ
  exact ⟨ν, h3, as_pre _ (as_prod hG.1 (fun δ h => (hG.2.2 δ).2 (as_out h)) h2)
    (freeAll_castSucc_of_tup hC hG h2 (hT K Ω m y hK hy).2)⟩

end
end AbsoluteGrothendieck.PuncturedLineGroup.LineFundamentalGroup
