import GaussianModel.Foundations.Laurent.OperatorCorrespondence.OperatorField
import GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LimitSheaf.Main
import GaussianModel.SteinbergRankThree.LineBundles.Isogeny.FlatSheaves.Main
import GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Realisation.Main
import GaussianModel.SteinbergRankThree.LineBundles.Isogeny.TateCurve.RationalUniformisation
import GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Twist.Lemmas
import GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LeadingTerm.Defs
import GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LeadingTerm.AdditionLaw
import GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LeadingTerm.LatticeDimension
import GaussianModel.SteinbergRankThree.LineBundles.Product.Odometer.DimensionMonomial
namespace SteinbergRankThree.Isogeny
open GaussianFoundations GaussianFoundations.Laurent Maass

theorem givesCopies {K : Lin} [Tensor K] [Complete K] [IsRich K] (z : ∀ (n : ℕ) (v : K.M), n ≠ 0 → n • v = 0 → v = 0)
    (h : HardSubspace₂.Separating (⊤ : Class K)) {τ} {t : ℚ} (e : parameter τ = t) : GivesCopies K t := fun ι _ _ _ => by
  have c : HasCompl K := fun _ _ => ⟨exists_isCompl_of_richOperatorField IsRich.out⟩
  obtain ⟨L, _, _, _, _, d, F, v, k⟩ := Limit.exists_sheaf h z c (fun f => bif f then .I else τ) (.inr : Bool ↪ ι ⊕ Bool)
  obtain ⟨M, _, _, _, -, d', u, a⟩ := F.exists_copies rfl v k
  refine ⟨M, _, d.trans d', _, _, _, ?_, a.subfamily (.inl : ι ↪ ι ⊕ Bool)⟩
  rw [← map_natCast scalar, ← map_intCast scalar, ← map_mul, Bool.cond_false, e]; exact congrArg _ (mod_cast t.mul_den_eq_num)

theorem exists_origin [Datum] [Tate] : ∃ O : Origin, Nonempty (Over (Neutral : Class O.L) Tate.t) :=
  exists_origin_over fun _ _ _ _ z h => givesCopies z h Tate.parameter_eq
