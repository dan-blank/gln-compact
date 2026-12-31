import GaussianModel.SteinbergRankThree.ArithmeticGroup.Eigenforms.Adelic
import GaussianModel.SteinbergRankThree.ArithmeticGroup.Places.PadicCompletion

noncomputable section

namespace SteinbergRankThree

open NumberField GaussianFoundations.Ideles TensorProduct

theorem Statement.Eigenform.exists_form [Datum] (f : Eigenform E D) (h : f.Steinberg lam) :
    ∃ (F : SteinbergForm) (t : ℝ), ∀ v i, f.α v i = (pnorm v : ℂ) ^ (t * Complex.I) * F.α v i := Forms.product.exists_form f h

end SteinbergRankThree
