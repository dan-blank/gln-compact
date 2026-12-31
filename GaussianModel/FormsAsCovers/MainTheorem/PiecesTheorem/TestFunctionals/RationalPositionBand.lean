import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.TotalSpaceUnits
import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.NarrowBand
import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.DeepUnits
import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Boxes.TotalSpaceComparison
import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Divisors.UnitInversePoles

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Cover
open GaussianFoundations Grand FormsAsCovers.Graph NumberField
open Grand.Limit (Divisors units IsConvex)
variable {n : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [IsGauss (Fld n)] {P : Type} [Divisors P] {c : P → Chain n} {Y : GaussianFoundations.Flow}

def IsAbove (good : (Y → ℝ) → (P → ℝ) → Prop) (r s : ℝ) (w : P → ℝ) : Prop :=
  ∃ κ > 0, ∀ (t : ℝ) (ψ : Y → ℝ), (∀ y, 0 < ψ y → |Y.pos y - s| ≤ r ∧ ψ y ≤ t * κ) → good ψ (t • w)

theorem IsAbove.mono {good good' : (Y → ℝ) → (P → ℝ) → Prop} {r s w} (h : IsAbove good r s w) (le : ∀ ψ u, good ψ u → good' ψ u) : IsAbove good' r s w :=
  h.imp fun _ => .imp_right fun k t ψ l => le _ _ (k t ψ l)

end Cover

namespace Total
open GaussianFoundations GaussianFoundations.Galois Grand Filter FormsAsCovers.Period FormsAsCovers.Powers FormsAsCovers.Cover.Model Square Total.Core NumberField FormsAsCovers.Summit.Prime FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations.Laurent (Op Products)
open FormsAsCovers.Cover.ClassField (sqMap)
open FormsAsCovers.Period.Over (extra)
open scoped Grand.Volume
variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] [FormsAsCovers.Graph.IsGauss (Fld n)] {𝓖 : Grand.Setting L n}
  {𝓗 : Grand.Setting L (FormsAsCovers.Graph.base n)} {S : Surface L n} (T : Total 𝓖 𝓗 S) (full : T.IsFull)

theorem eventually_absorbs_all {F : CoverField L} (le : F.field ≤ S.F.field) (𝓣 : F.Two) {ι : Type} [Countable ι] {x : ι → ℕ → InvertibleMatrixClass F.Sq} {χ : ι → ℕ →₀ ℝ}
    (h : ∀ i, ∀ H ∈ S.F.sqSizes, H.matrixSizes.Agree Variety.late (InvertibleMatrixClass.emb (sqMap le) <| x i ·) (S.unit (χ i))) :
    ∀ᶠ A in (T.toBase full).counted.aligned, ∀ i, Absorbs (T.marking full le 𝓣) A (T.equation full (χ i)) (x i) := by
  classical
  obtain ⟨f, inj⟩ := exists_injective_nat ι
  refine ⟨fun k => (Finset.preimage {k} f inj.injOn).image (T.equation full <| χ ·), (eventually_countable_forall.2 fun j => eventually_matrices (W := (T.toBase full).counted)
    (ψ := T.equation full (χ j)) (a := fun i => Laurent.OpHom.ofFEmb (T.marking full le 𝓣).emb (Volume.ofMap (x j i).rep.1)) ?_).mono
      fun A k m j => have m := m (f j) (T.equation full (χ j)) (Finset.mem_image.2 ⟨j, by simp, rfl⟩); ⟨_, m, k j _ m⟩⟩
  specialize h j
  generalize x j = x, χ j = χ at h
  have mono : S.factor.monos.Mono (0, χ) fun i => Laurent.OpHom.ofFEmb (sqMap le) (Volume.ofMap (x i).rep.1) := ⟨fun i => Auto.hom (sqMap le).toHom (x i).rep, fun H m => by
    simp only [← InvertibleMatrixClass.emb_matrixClass, InvertibleMatrixClass.matrixClass_rep]
    exact (h H m).trans (by simpa using! (S.two.isUnits_sq.agrees_one H m).mul (S.isUnits.agrees_rep χ H m)), funext fun i => Laurent.Op.graph_inj.1 (by simp [Auto.val_hom])⟩
  have same {Ω} [Tensor Ω] [Complete Ω] [Products Ω] (τ : SitedFieldEmbedding S.F.Sq Ω) (a : Op F.Sq) :
    Laurent.OpHom.ofFEmb (τ.comp (sqMap le)) a = Laurent.OpHom.ofFEmb τ (Laurent.OpHom.ofFEmb (sqMap le) a) := Laurent.Op.graph_inj.1 (by simp)
  exact (congrArg _ (funext fun _ => same (full.source.𝓚.emb none) _)).mpr (full.source.𝓚.mono_op full.source.𝓢 (j := none) mono)

end FormsAsCovers.Summit.Total
