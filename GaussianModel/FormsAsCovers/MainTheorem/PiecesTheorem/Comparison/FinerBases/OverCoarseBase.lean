import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Boxes.TotalSpaceComparison
import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.FinerCovers.JointAtlas
import GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Subquotient.JetAction

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Total
open GaussianFoundations GaussianFoundations.Galois Grand Filter FormsAsCovers.Period FormsAsCovers.Powers FormsAsCovers.Cover.Model Square Total.Core NumberField FormsAsCovers.Summit.Prime FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations.Laurent (Op Products)
open FormsAsCovers.Cover.ClassField (sqMap)
open FormsAsCovers.Period.Over (extra)
open FormsAsCovers.Near.Diagonal (scale)
open scoped Grand.Volume

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] [FormsAsCovers.Graph.IsGauss (Fld n)] {𝓖 : Grand.Setting L n}
  {𝓗 : Grand.Setting L (FormsAsCovers.Graph.base n)} {S₀ S : Surface L n} {T₀ : Total 𝓖 𝓗 S₀} {T : Total 𝓖 𝓗 S} (g : T₀.Hom T) (full₀ : T₀.IsFull)
  (full : T.IsFull) {F : CoverField L} (le : F.field ≤ S.F.field) (𝓣 : F.Two)

namespace Hom

abbrev marking : Marked F (g.link full₀ full).base.counted := marked (W := (g.link full₀ full).base.counted) (full.holds.restrict le 𝓣)

theorem eventually_marked {Y} (B : FormsAsCovers.Near.Diagonal.Base 𝓣 Y) : ∀ᶠ A in (g.link full₀ full).base.counted.aligned, IsBase (g.marking full₀ full le 𝓣) B A := by
  classical
  refine ⟨fun _ => Finset.univ.image full.holds.half, (eventually_suits _ B (scales_self (W := (g.link full₀ full).base.counted) (full.holds.restrict le 𝓣))).mono fun A s h => ?_⟩
  have m (j) := h 0 _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  exact ⟨s, ⟨0, m⟩, vol_poles (marked (W := (g.link full₀ full).base.counted) full.holds) m (vol_box full)⟩

theorem eventually_flowed {F : CoverField L} (le : F.field ≤ S.F.field) {𝓣 : F.Two} {V} (B : FormsAsCovers.Near.Diagonal.Base 𝓣 V) {r : Fin 2 → ℚ} (pos : ∀ j, 0 < r j) :
    ∀ᶠ A in (g.link full₀ full).base.counted.aligned, IsBase ((g.marking full₀ full le 𝓣).flow r) B A :=
  ((g.eventually_marked full₀ full le 𝓣 B).and (Counted.aligned_le (eventually_suits _ B (scales_flow (W := (g.link full₀ full).base.counted) (full.holds.restrict le 𝓣) pos)))).mono
    fun _ h => h.1.scaled (scales_flow _ pos) h.2

abbrev equation (χ : ℕ →₀ ℝ) : (g.link full₀ full).base.counted.E := Pi.single none (0, χ)

theorem mono_equation {x : ℕ → InvertibleMatrixClass F.Sq} {χ} (h : ∀ H ∈ S.F.sqSizes, H.matrixSizes.Agree Variety.late (InvertibleMatrixClass.emb (sqMap le) <| x ·) (S.unit χ)) :
    (g.link full₀ full).base.counted.monos.Mono (g.equation full₀ full χ) fun i => Laurent.OpHom.ofFEmb (g.marking full₀ full le 𝓣).emb (Volume.ofMap (x i).rep.1) := by
  have mono : S.factor.monos.Mono (0, χ) fun i => Laurent.OpHom.ofFEmb (sqMap le) (Volume.ofMap (x i).rep.1) := ⟨fun i => Auto.hom (sqMap le).toHom (x i).rep, fun H m => by
    simp only [← InvertibleMatrixClass.emb_matrixClass, InvertibleMatrixClass.matrixClass_rep]
    exact (h H m).trans (by simpa using! (S.two.isUnits_sq.agrees_one H m).mul (S.isUnits.agrees_rep χ H m)), funext fun i => Laurent.Op.graph_inj.1 (by simp [Auto.val_hom])⟩
  have same {Ω} [Tensor Ω] [Complete Ω] [Products Ω] (τ : SitedFieldEmbedding S.F.Sq Ω) (a : Op F.Sq) :
    Laurent.OpHom.ofFEmb (τ.comp (sqMap le)) a = Laurent.OpHom.ofFEmb τ (Laurent.OpHom.ofFEmb (sqMap le) a) := Laurent.Op.graph_inj.1 (by simp)
  exact (congrArg _ (funext fun _ => same (full.source.𝓚.emb none) _)).mpr (full.source.𝓚.mono_op full.source.𝓢 (j := none) mono)

theorem val_square (r χ) (p : (g.link full₀ full).base.Place) :
    (g.link full₀ full).base.counted.val p (Pi.single none (r, χ)) = -((T.place p.1).1.chain.val (legs n r) + extra (T.place p.1).2 χ) := by
  refine (congrArg (T.val p.1) (expMap_single (𝓕 := Over.factors 𝓖 𝓗 S.factor) (g := lower) none (r, χ))).trans ((map_neg (Over.val _) _).trans (congrArg _ ?_))
  change (T.place p.1).1.chain.val (0 + legs n r) + (T.place p.1).1.det.val 0 + _ = _
  rw [zero_add, map_zero, add_zero]; rfl

end FormsAsCovers.Summit.Total.Hom
