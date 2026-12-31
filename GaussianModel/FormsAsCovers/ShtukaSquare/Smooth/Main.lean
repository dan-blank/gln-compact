import GaussianModel.FormsAsCovers.ShtukaSquare.Smooth.ModuleLowerBound
import GaussianModel.FormsAsCovers.ShtukaSquare.DirectImage.General

noncomputable section
namespace FormsAsCovers.Blur.Image.Space₂
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms
open Gens (all)
variable {R : Type} [OpField R] {𝒮 : ℝ × ℝ → AddSubgroup R} {B : Space₂ 𝒮} {𝔞 𝔟 : Gens R}

theorem Keeps.excess_eq {γ : R →+* R} (k : B.Keeps γ) (a : 𝔞 ⊆ all 𝒮) (b : 𝔟 ⊆ all 𝒮) (D) : B.excess (Prod.map id γ '' 𝔞) (Prod.map id γ '' 𝔟) D = B.excess 𝔞 𝔟 D := by
  have this {𝔞 : Gens R} (a : 𝔞 ⊆ all 𝒮) : B.excess (Prod.map id γ '' 𝔞) ∅ D = B.excess 𝔞 ∅ D := by
    simpa only [excess, ideal, iSup_image, iSup_emptyset, iSup_subtype, Prod.map_fst, Prod.map_snd, id] using k.iSup D fun p : 𝔞 => a p.2
  have e := this (Set.union_subset b a)
  rw [Set.image_union, B.excess_union, B.excess_union, this b, Set.union_empty, Set.union_empty] at e
  exact (ENNReal.add_right_inj (B.len_ne_top (B.isSub_Γ.ideal_le b))).1 e

end FormsAsCovers.Blur.Image.Space₂

namespace FormsAsCovers.Blur.Diagonal
open Grand GaussianFoundations GaussianFoundations.Laurent Filter Topology Image Square
open Grand.Variety (ev od commute_evenEmbedding_oddEmbedding)
open Gens (all)
open scoped ENNReal NNReal

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝔎 𝔾 ℒ R ι : Type} [Group 𝔎] [Group 𝔾] [Preorder ℒ] [OrderBot ℒ] {𝓒 : Cells n 𝔎 ℒ}
  {S : Square L n} {K : Space₂ S.sec} {C₀ C ρ κ Λ c₁ c₂ c w t T : ℝ} [Sections R] [MulSemiringAction 𝔾 R] {Y : Geometry R} {y x : R →ₒ S.R}

namespace Cells.Action
variable (a : 𝓒.Action S 𝔾)

variable (Y y x C) in
structure IsProduct : Prop where
  right : a.levels.Side Y.toSpace x true
  left : a.levels.Side Y.toSpace y false
  image : HasImage S.space₂ Y.toSpace x
  swap : HasImage S.space₂.swap Y.toSpace y
  uniform : Y.Uniform 𝔾 C
  pos : 0 < C
  ample : Y.Ample

variable {a} (h : a.IsProduct C Y y x) [Finite ι]
include h

variable [IsDirectedOrder ℒ] (pure : S.IsPure) (small : 𝓒.IsSmall S C₀) (sharp : S.IsSharp K (𝓒.set ⊥) ρ κ) (pρ : 0 < ρ) (pκ : 0 < κ)
include pure small sharp pρ pκ

end Cells.Action
end FormsAsCovers.Blur.Diagonal
