import ArtinConjecture.GaloisFields.ClassFieldTheory.NormCharacter.IdeleModels
import Functoriality.SmallRank.AutomorphicForms.BaseChangeGL1.NormLift
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated

open NumberField IsDedekindDomain ArtinGalois.AutZ Filter Topology
open scoped Classical
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace ArtinGaloisProofs.CharacterNormComposite

variable {K : Type} [Field K] [NumberField K]

theorem preconnectedSpace_infiniteAdele : PreconnectedSpace (InfiniteAdeles₂ K) := by
  have : ∀ v : InfinitePlace K, PreconnectedSpace v.Completion := fun v => by
    rcases v.isReal_or_isComplex with h | h
    · exact (InfinitePlace.Completion.isometryEquivRealOfIsReal h).symm.surjective.denseRange.preconnectedSpace
        (InfinitePlace.Completion.isometryEquivRealOfIsReal h).symm.continuous
    · exact (InfinitePlace.Completion.isometryEquivComplexOfIsComplex h).symm.surjective.denseRange.preconnectedSpace
        (InfinitePlace.Completion.isometryEquivComplexOfIsComplex h).symm.continuous
  exact inferInstanceAs (PreconnectedSpace ((v : InfinitePlace K) → v.Completion))

theorem apply_eq_of_continuous_ai_af {f : InfiniteAdeles₂ K → FiniteAdeles₇ K} (hf : Continuous f) (a b : InfiniteAdeles₂ K) : f a = f b :=
  AutomorphicRepresentationsGL.ext_ev fun v => by
    have := preconnectedSpace_infiniteAdele (K := K)
    exact (isPreconnected_univ.image _ ((AutomorphicRepresentationsGL.ev_cont v).comp hf).continuousOn).subsingleton ⟨a, trivial, rfl⟩ ⟨b, trivial, rfl⟩

theorem cpt_zero {S : AddSubgroup ℂ} (h : Bornology.IsBounded (S : Set ℂ)) {z : ℂ} (hz : z ∈ S) : z = 0 := by
  obtain ⟨C, hC⟩ := h.exists_norm_le
  by_contra n
  obtain ⟨m, hm⟩ := exists_nat_gt (C / ‖z‖)
  have h2 := hC _ (S.nsmul_mem hz m)
  rw [nsmul_eq_mul, norm_mul, Complex.norm_natCast] at h2
  rw [div_lt_iff₀ (norm_pos_iff.2 n)] at hm
  linarith

theorem finiteAdele_to_complex_eq_zero {f : FiniteAdeles₇ K → ℂ} (hf : Continuous f) (ha : ∀ x y, f (x + y) = f x + f y)
    (hm : ∀ x y, f (x * y) = f x * f y) (x : FiniteAdeles₇ K) : f x = 0 := by
  have f1 : f 1 = 0 := by
    let g : FiniteAdeles₇ K →+ ℂ := AddMonoidHom.mk' f ha
    refine cpt_zero (S := (AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ K).toAddSubgroup.map g) ?_ ⟨1, one_mem (AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ K), rfl⟩
    exact (AutomorphicRepresentationsGL.isCompact_integralFiniteAdeles₄.image hf).isBounded
  rw [← mul_one x, hm, f1, mul_zero]

theorem toIdeleModel_map_adelicExtension {c : K ≃+* K} {i : RamanujanSelberg.Ad K ≃+* RamanujanSelberg.Ad K} (h : AdExt c i) (z : (RamanujanSelberg.Ad K)ˣ) :
    toI K (Units.map i.toRingHom.toMonoidHom z) = AutomorphicRepresentationsGL.cjI c (toI K z) := by
  let p1 : InfiniteAdeles₂ K × FiniteAdeles₇ K → RamanujanSelberg.Ad K := id
  have cp1 : Continuous p1 := continuous_id
  have b0 : ∀ (σ : Emb K) (b : FiniteAdeles₇ K), infiniteAdeleEmbedding σ (i (p1 (0, b))).1 = 0 := fun σ =>
    finiteAdele_to_complex_eq_zero ((continuous_infiniteAdeleEmbedding σ).comp (continuous_fst.comp (h.1.comp (cp1.comp (continuous_const.prodMk continuous_id)))))
      (fun x y => by
        rw [show p1 ((0 : InfiniteAdeles₂ K), x + y) = p1 (0, x) + p1 (0, y) from Prod.ext (add_zero (0 : InfiniteAdeles₂ K)).symm rfl, map_add]
        exact map_add (infiniteAdeleEmbedding σ) _ _)
      (fun x y => by
        rw [show p1 ((0 : InfiniteAdeles₂ K), x * y) = p1 (0, x) * p1 (0, y) from Prod.ext (mul_zero (0 : InfiniteAdeles₂ K)).symm rfl, map_mul]
        exact map_mul (infiniteAdeleEmbedding σ) _ _)
  have a0 : ∀ a : InfiniteAdeles₂ K, (i (p1 (a, 0))).2 = 0 := fun a => by
    exact (apply_eq_of_continuous_ai_af (continuous_snd.comp (h.1.comp (cp1.comp (continuous_id.prodMk continuous_const)))) a 0).trans
      (congrArg Prod.snd (map_zero i))
  have spl : ∀ w : RamanujanSelberg.Ad K, i w = i (p1 (w.1, 0)) + i (p1 (0, w.2)) := fun w => by
    rw [← map_add]
    exact congrArg i (Prod.ext (add_zero w.1).symm (zero_add w.2).symm)
  have inf : ∀ (σ : Emb K) (w : RamanujanSelberg.Ad K), infiniteAdeleEmbedding σ (i w).1 = infiniteAdeleEmbedding σ (i (p1 (w.1, 0))).1 := fun σ w => by
    rw [spl w]
    exact (map_add (infiniteAdeleEmbedding σ) _ _).trans (by rw [b0]; exact add_zero _)
  have fin : ∀ w : RamanujanSelberg.Ad K, (i w).2 = (i (p1 (0, w.2))).2 := fun w => by
    rw [spl w]
    show (i (p1 (w.1, 0))).2 + _ = _
    rw [a0, zero_add]
  refine AutomorphicRepresentationsGL.idele_ext_embeddingComponent (fun σ => Units.ext ?_) (Units.ext ?_)
  · rw [embeddingComponent_toIdeleModel, LocalCoefficients.BaseChangeRankOne.ecp_cjI_eq_ecp_comp, embeddingComponent_toIdeleModel]
    show infiniteAdeleEmbedding σ (i (z : RamanujanSelberg.Ad K)).1 = infiniteAdeleEmbedding _ (z : RamanujanSelberg.Ad K).1
    rw [inf]
    refine congrFun ((InfiniteAdeleRing.denseRange_algebraMap K).equalizer
      (g := fun a => infiniteAdeleEmbedding σ (i (p1 (a, 0))).1) (h := fun a => infiniteAdeleEmbedding (σ.comp c.toRingHom) a)
      ((continuous_infiniteAdeleEmbedding σ).comp (continuous_fst.comp (h.1.comp (cp1.comp (continuous_id.prodMk continuous_const)))))
      (continuous_infiniteAdeleEmbedding _) (funext fun x => ?_)) _
    show infiniteAdeleEmbedding σ (i (p1 (algebraMap K (InfiniteAdeles₂ K) x, 0))).1 = infiniteAdeleEmbedding _ (algebraMap K (InfiniteAdeles₂ K) x)
    rw [infiniteAdeleEmbedding_algebraMap, show algebraMap K (InfiniteAdeles₂ K) x = (algebraMap K (RamanujanSelberg.Ad K) x).1 from rfl, ← inf, h.2]
    exact infiniteAdeleEmbedding_algebraMap σ (c x)
  · show (i (z : RamanujanSelberg.Ad K)).2 = AutomorphicRepresentationsGL.afH c (z : RamanujanSelberg.Ad K).2
    rw [fin]
    refine congrFun (AutomorphicRepresentationsGL.ring_ext (f := fun b => (i (p1 (0, b))).2) (f' := fun b => AutomorphicRepresentationsGL.afH c b)
      (continuous_snd.comp (h.1.comp (cp1.comp (continuous_const.prodMk continuous_id)))) AutomorphicRepresentationsGL.continuous_finiteAdeleTransport fun x => ?_) _
    show (i (p1 (0, algebraMap K (FiniteAdeles₇ K) x))).2 = _
    rw [show algebraMap K (FiniteAdeles₇ K) x = (algebraMap K (RamanujanSelberg.Ad K) x).2 from rfl, ← fin, h.2]
    exact (AutomorphicRepresentationsGL.finiteAdeleTransport_algebraMap x).symm

def toH (χ : HeckeCharacter₂ K) : AutomorphicRepresentationsGL.Hecke K where
  χ := χ.χ.comp (ofI K)
  cont := χ.cont.comp continuous_ofIdeleModel
  triv x := by
    show χ.χ (ofI K (AutomorphicRepresentationsGL.principalIdele₂ K x)) = 1
    rw [← toIdeleModel_algebraMap, ofIdeleModel_toIdeleModel]
    exact χ.triv x

end ArtinGaloisProofs.CharacterNormComposite
