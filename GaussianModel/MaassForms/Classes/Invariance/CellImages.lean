import GaussianModel.MaassForms.Classes.Invariance.SubsystemExcess
import GaussianModel.MaassForms.Classes.Invariance.QuotientSlopes
import GaussianModel.MaassForms.Classes.Hull.Boxes
import GaussianModel.MaassForms.Classes.Product.Hom
import GaussianModel.MaassForms.Classes.Hull.ThinCellSlopes
import GaussianModel.MaassForms.Classes.Variety
import GaussianModel.MaassForms.Curve.Ideals

noncomputable section
namespace Maass
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Invariance

section
variable {Ω Ω' : Lin} [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] {ι ι' : Type} {V : Product Ω ι} {V' : Product Ω' ι'} {e : ι ↪ ι'} {c : ι → ℝ}
  {X Y : Sys Ω} {i : ι} {N A : Ω.Sub Unit} {ε : ℝ} {T : Frame Ω (V.curve i).G (V.curve i).P}

theorem Invariance.bundle_emb_cell (m : T ∈ V.frames i) (α : Profile _) : Bdl ((V.height i).emb (T.K (α.about (V.pt i)))) :=
  ((V.isVar i).bdl_iff (V.finiteHeight_kernel m α).1).2 ((V.var i).subbundle_kernel (V.frames_subset i m) α)

theorem Invariance.h0_cell (m : T ∈ V.frames i) (α : Profile _) {w} (l : w ≤ α.mass) : h0 ⊥ ((V.height i).emb (T.K (α.about (V.pt i)))) w ≤ 0 := by
  have := (V.curve i).rich
  rw [(V.isVar i).h0_eq ((V.finiteHeight_iff₂.1 (V.finiteHeight_kernel m α)).2 i)]
  exact ((V.var i).h0_K_le (V.frames_subset i m) α w).trans (by simp [l])

theorem Product.Hom.exists_stretches (f : V.Hom V' e c) (i) : ∃ ψ : SitedFieldEmbedding (V.height i).L (V'.height (e i)).L, Stretches ψ (c i) ∧
    ∀ X : Ω.Sub Unit, V.field X → ψ ((V.height i).emb X) = (V'.height (e i)).emb (f.emb X) := by
  have v := V.isVar i; have v' := V'.isVar (e i)
  have r ⦃μ : Type⦄ [Finite μ] (X : (V.height i).L.Sub μ) : (V.height i).emb.range X := v.surjective X
  obtain ⟨ψ, h⟩ : ∃ ψ : SitedFieldEmbedding (V.height i).L (V'.height (e i)).L, ∀ X : Ω.Sub Unit, V.field X → ψ ((V.height i).emb X) = (V'.height (e i)).emb (f.emb X) :=
    ⟨((V'.height (e i)).emb.comp f.emb fun _ _ _ => f.field).after ((V.height i).emb.symm.after (.id _) fun _ _ _ => r _) fun _ _ X => PartialFieldEmb.symm_mem _ (r X),
      fun X x => congrArg (fun X => (V'.height (e i)).emb (f.emb X)) (PartialFieldEmb.symm_apply_apply _ x)⟩
  have out {Y : (V.height i).L.Sub Unit} (y : Degrees.Bdl Y) : ∃ X, (V.height i).emb X = Y ∧ V.field X ∧ (V.var i).Subbundle₃ X := by
    obtain ⟨X, x, rfl⟩ := r Y; exact ⟨X, rfl, x, (v.bdl_iff x).1 y⟩
  refine ⟨ψ, ⟨f.pos i, fun y => ?_, fun y => ?_, fun w y => ?_, fun M => ?_⟩, h⟩
  · obtain ⟨X, rfl, x, b⟩ := out y; rwa [h X x, v'.bdl_iff (f.field x), f.var_finiteHeight_emb_iff i x]
  · obtain ⟨X, rfl, x, b⟩ := out y; rw [h X x, v'.ht_eq (f.field x), v.ht_eq x]; exact f.ht_eq i x
  · obtain ⟨X, rfl, x, b⟩ := out y; rw [h X x, v'.h0_eq ((f.var_finiteHeight_emb_iff i x).2 b), v.h0_eq b, f.h0 i w x]
  obtain ⟨α, a⟩ := exists_profile_mass (G := (V.curve i).G) (abs_nonneg M)
  have m := V.frame_mem i (α.mass + 1)
  exact ⟨_, bundle_emb_cell m α, by simp [(V.height i).emb.rk_eq (V.finiteHeight_kernel m α).1, Frame.rk_K, Frame.unit_pos], h0_cell m α (a ▸ le_abs_self M)⟩

theorem Product.Hom.even (f : V.Hom V' e c) {D t η} (x : X.Over V.const V.field) (h : (V.height i).Even X D t η) :
    (V'.height (e i)).Even (f.sys X) (c i * D) (c i * t) η := by
  obtain ⟨ψ, s, p⟩ := f.exists_stretches i
  refine ((V'.height (e i)).even_sys (f.const x.source) (f.field x.kernel)).2 ?_
  rw [← p _ (V.const_le x.source), ← p _ x.kernel]; exact s.isEven ((V.height i).neutral x.source).1 h

namespace Invariance

variable (V) in
structure Sharp (i : ι) (E : Sys Ω) (w m ε : ℝ) : Prop where
  «over» : E.Over V.const (V.fieldOn {i})
  size : E.size / E.rank = m
  even : (V.height i).Even E w (w * ε) ε
  stable : Stable (V.fieldOn {i}ᶜ) E ε
  existsSmallMeanMultiplicity : ∃ (Y : Sys Ω) (t : ℝ), 0 < t ∧ Y.Over V.const (V.fieldOn {i}) ∧ (V.height i).Even Y (w * t) (w * ε) ε ∧ HasSmallMeanMultiplicity V.const (E * Y) ((1 + ε) * (t * m)) ε

variable {s : Finset ι} {E : ι → Sys Ω} {w m : ι → ℝ}

theorem Sharp.prod (h : ∀ i ∈ s, Sharp V i (E i) (w i) (m i) ε) : (∏ i ∈ s, E i).Over V.const (V.fieldOn s) ∧
    (∏ i ∈ s, E i).size / (∏ i ∈ s, E i).rank = ∏ i ∈ s, m i ∧ Stable (V.fieldOn (↑s)ᶜ) (∏ i ∈ s, E i) (s.card * ε) := by
  classical
  refine ⟨.prod fun i k => (h i k).over.mono le_rfl (V.fieldOn_mono (by simpa)), ?_⟩
  induction s using Finset.induction with
  | empty => simpa using Stable.one
  | insert i s n ih =>
    obtain ⟨a, h⟩ := Finset.forall_mem_insert .. |>.1 h
    simp only [Finset.prod_insert n, Finset.card_insert_of_notMem n, Sys.size_mul, Sys.rank_mul, mul_div_mul_comm, a.size, (ih h).1, true_and]
    exact ((a.stable.mono (V.fieldOn_mono (by simp)) le_rfl).mul (ih h).2 (V.fieldOn_mono (by simp))
      (a.over.mono (V.const_le_fieldOn _) (V.fieldOn_mono (by simpa))) (.prod fun j k => (h j k).over.mono (V.const_le_fieldOn _) le_top)).mono le_rfl (by push_cast; linarith)

theorem HasSmallMeanMultiplicity.prod {k F : SubField Ω} (h : ∀ i, HasSmallMeanMultiplicity k (E i) (m i) ε) (o : ∀ i, (E i).Over k F) : HasSmallMeanMultiplicity k (∏ i ∈ s, E i) (∏ i ∈ s, m i) (s.card * ε) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using HasSmallMeanMultiplicity.one
  | insert i s n ih => simpa [n, add_mul, add_comm] using (h i).mul ih (o i) (.prod fun i _ => o i)

end Invariance
end

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] {𝓥 : Products Ω ι}

end Maass
