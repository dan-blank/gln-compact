import GaussianModel.SteinbergForms.FilledFibre.Ultralimit.ValuesDetermineAction
import GaussianModel.SteinbergForms.FilledFibre.Ultralimit.InvertingUnits
import GaussianModel.RankTwo.Foundations.Weights.RieszExtension
import GaussianModel.RankTwo.Foundations.Weights.Constructions

noncomputable section
namespace SteinbergForms.Filling
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology
open SteinbergRankThree (Bop)
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Bop (Deep)
open Divisor (Ample std)
variable [SteinbergRankThree.Datum] {n : ℕ} {K : Lin} [Tensor K] [ValuedField K] {Λ : Type}

open Limit

namespace Frames.List
variable {Y : Frames n K} (v : Y.List) {D : Divisor n} {a b p : Y.Pt → Bop K}

def Limits : Prop := ∀ {J A : Type} [Countable J] [Countable A] {D : J → Divisor n} {E : Divisor n} {ε : ℕ → ℝ} {q : ℕ → J → Y.Pt → Bop K}
    (u : A → Finset J) {c : A → J → Y.Pt → Bop K} {s t L : A → ℝ} {S : Set Site}, S.Countable → Tendsto ε atTop (𝓝 0) →
    (∀ k j, v.Integral (D j + ε k • E) (q k j)) → (∀ a j, ∃ F, Y.IsFraction F (c a j)) →
    (∀ a, Tendsto (fun k => v.length (s a) (t a) (∑ j ∈ u a, c a j * q k j)) atTop (𝓝 (L a))) →
    ∃ x : J → Y.Pt → Bop K, (∀ j, v.Integral (D j) (x j)) ∧ ((∀ k j, Off S (q k j)) → ∀ j, Off S (x j)) ∧
      ∀ a, v.length (s a) (t a) (∑ j ∈ u a, c a j * x j) = L a

theorem length_eq_of_lattice (h : ∀ᶠ y in Y.large, (a y).lattice = (b y).lattice) (s t) : v.length s t a = v.length s t b :=
  v.mean.congr_ae (f := fun y => lenIn s t (a y)) (g := fun y => lenIn s t (b y)) ((h.filter_mono v.ae_le).mono fun _ h => by simp [lenIn, h])

variable {v}

theorem _root_.SteinbergForms.Filling.Forms.Unital.length (h : Y.Unital p) (v : Y.List) : v.length 0 1 p = 1 := by
  rw [v.length_eq_of_lattice (b := 1) (by simpa using h.unit)]; simp [List.length, lenIn, len_ball_ball]

end Frames.List

end SteinbergForms.Filling
