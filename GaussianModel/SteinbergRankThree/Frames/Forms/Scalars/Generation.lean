import GaussianModel.SteinbergRankThree.Frames.Forms.Scalars.ConvergentSums
import GaussianModel.SteinbergRankThree.Lamination.ExactSequences.Koszul
import GaussianModel.SteinbergRankThree.Lamination.ExactSequences.Colourings
import GaussianModel.SteinbergRankThree.Lamination.ExactSequences.RegularModules.Basic
import GaussianModel.SteinbergRankThree.Lamination.Ordinary.CanonicalBundle

noncomputable section

namespace SteinbergRankThree.Lam.Terms

open GaussianFoundations Maass RankTwoForms Half Filter

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {Q Q' : Terms σ Hs G} {u v w : ℝ}

structure HasWidth (Q : Terms σ Hs G) (w : ℝ) : Prop where
  nonneg : 0 ≤ w
  mem : Q.In (canonical w)
  le : Q.IsBoundedByWeight fun i z => canon z ^ expo w i

theorem hasWidth_one : (one : Terms σ Hs G).HasWidth 0 := ⟨le_rfl, canonical_zero (σ := σ) ▸ in_one, by simp [IsBoundedByWeight]⟩

namespace HasWidth

theorem mul (h : Q.HasWidth v) (k : Q'.HasWidth w) (e : u = v + w) : (Q.mul Q').HasWidth u :=
  e ▸ ⟨add_nonneg h.1 k.1, (h.mem.mul k.mem).same (canonical_add h.1 k.1).symm,
    (h.le.mul k.le).mono ((scaledExponent_add h.1 k.1).mono fun i e z => by rw [e, pow_add])⟩

theorem pow (h : Q.HasWidth w) : ∀ n : ℕ, (Q.pow n).HasWidth (n * w)
  | 0 => by simpa [Terms.pow] using hasWidth_one
  | n + 1 => h.mul (h.pow n) (by push_cast; ring)

theorem op_mem (h : Q.HasWidth v) {L : Label K Hs Γ G} {s} (m : s ∈ L.sections (canonical w)) (p : 0 ≤ w) (e : u = v + w) :
    Q.op L.toCuts s ∈ L.sections (canonical u) := h.mem.op_mem (e ▸ canonical_add h.1 p) m

end HasWidth

end SteinbergRankThree.Lam.Terms
