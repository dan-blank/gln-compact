import GaussianModel.SteinbergRankThree.Lamination.Diagonals.Frame
import GaussianModel.MaassForms.RichFields.RichSubfields

noncomputable section

namespace SteinbergRankThree.Lam
open GaussianFoundations Maass RankTwoForms Half Filter Function Set MulOpposite
open scoped NNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {R : Set Site} {c : Bop K}

variable {Z Z' : Set G} {z : Hs} {t : ℝ} {A : σ → (Hs → Cl) → Hs → Cl}

namespace Framing
variable (F : Framing K)

structure Lifts (Z : Set G) (z : Hs) (t : ℝ) (Φ : F.label.End) (c : Bop K) : Prop where
  proj_mul : F.source.proj * c = c
  jets : F.label.jetsOn Z z t (op c • F.source.sec) = F.label.jetsOn Z z t (Φ F.source.sec)

variable {F} {Φ : F.label.End}

theorem Lifts.mono {t'} (h : F.Lifts Z z t Φ c) (m : MeasurableSet Z) (m' : MeasurableSet Z') (a : Z' ⊆ Z) (b : t' ≤ t) : F.Lifts Z' z t' Φ c :=
  ⟨h.1, by rw [← Cuts.jetsOn_jetsOn m' m a b, h.2, Cuts.jetsOn_jetsOn m' m a b]⟩

end Framing

end SteinbergRankThree.Lam
