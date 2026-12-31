import GaussianModel.RankTwo.HybridCorrelationCriterion.Degenerations.Monotonicity.SurfaceRestriction
import GaussianModel.RankTwo.HybridCorrelationCriterion.Degenerations.Monotonicity.TiltedHeight
import GaussianModel.RankTwo.HybridCorrelationCriterion.ProductOfSurfaces.Fibre.UltrapowerClasses
import GaussianModel.RankTwo.HybridCorrelationCriterion.Degenerations.Monotonicity.Main
import GaussianModel.RankTwo.HybridCorrelationCriterion.Degenerations.InductiveStep
import GaussianModel.SteinbergRankThree.Descent.Walls.Defs
import GaussianModel.RankTwo.HybridCorrelationCriterion.Degenerations.Height
import GaussianModel.SteinbergRankThree.Descent.Walls.IndependentCopies

noncomputable section
namespace SteinbergRankThree.Descent.Steps.Chain
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms RankTwoForms.Surf RankTwoForms.Hybrid
variable {K F : RankTwoForms.Ground} {e : K.Hom F} {n i j m l : ℕ} (c : OrderedCopies e.emb n)

def fld (m : ℕ) : SubField c.A := c.field (min m n)

instance : IsRich (fld c m).lin := (c.rich _ (min_le_right ..)).isRich_lin

theorem fld_mono (h : m ≤ l) : fld c m ≤ fld c l := c.mono (min_le_min_right _ h)

variable [NeZero n]

def low (i : ℕ) : SitedFieldEmbedding K.k (fld c 0).lin :=
  ((c.high (i % n)).comp e.emb).codRestrict _ fun _ _ X => c.mono (Nat.zero_le _) (c.low_mem _ (Nat.mod_lt _ (NeZero.pos n)) X)

@[simp] theorem incl_low {ι : Type} [Finite ι] (X : K.k.Sub ι) : (fld c 0).incl (low c i X) = c.high (i % n) (e.emb X) := SitedFieldEmbedding.incl_codRestrict ..

abbrev first : Multi := ⟨(fld c 0).lin, fun i => K.S.map (low c i)⟩
abbrev toFirst (i) : K.Hom ((first c).ground i) := K.toMap _
abbrev stage (m : ℕ) : Multi := (first c).map (SubField.inclusion (fld_mono c m.zero_le))
abbrev toStage (m) : (first c).Hom (stage c m) := (first c).toMap _

def copy (h : i % n < m) : SitedFieldEmbedding F.k (fld c m).lin :=
  have p := Nat.mod_lt i (NeZero.pos n); (c.high (i % n)).codRestrict _ fun _ _ X => c.mono (le_min h p) (c.high_mem _ p X)

@[simp] theorem incl_copy {ι : Type} [Finite ι] (h : i % n < m) (X : F.k.Sub ι) : (fld c m).incl (copy c h X) = c.high (i % n) X := SitedFieldEmbedding.incl_codRestrict ..

theorem copy_comp (h : i % n < m) : (copy c h).comp e.emb = (SubField.inclusion (fld_mono c m.zero_le)).comp (low c i) :=
  SitedFieldEmbedding.ext fun _ _ _ => (fld c m).incl.eq_iff.1 (by simp)

abbrev high (h : i % n < m) : F.Hom ((stage c m).ground i) := ⟨copy c h, e.change.cancel ((toFirst c i).change.trans ((toStage c m).change i)) (copy_comp c h)⟩

end SteinbergRankThree.Descent.Steps.Chain
