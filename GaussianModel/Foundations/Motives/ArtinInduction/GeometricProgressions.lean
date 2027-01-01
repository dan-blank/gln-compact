import GaussianModel.Foundations.Zeros.EulerProduct.UnitaryEulerFactor

noncomputable section
namespace GaussianFoundations.Motives.Induction
open Polynomial Set

def geom : ℂ →* ℕ → ℂ := MonoidHom.pi fun k => powMonoidHom (k + 1)

@[simp] theorem geom_apply (z k) : geom z k = z ^ (k + 1) := rfl

def sums : Subring (ℕ → ℂ) := .closure (MonoidHom.mrange geom)

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℂ)

theorem trace_pow (k : ℕ) : (B ^ k).trace = (B.charpoly.roots.map (· ^ k)).sum := by
  simpa [← Matrix.toLin'_pow] using Zeros.LFun.trace_pow B.toLin' k

theorem det_aeval (p : ℂ[X]) : (aeval B p).det = (B.charpoly.roots.map p.eval).prod := by
  have card : B.charpoly.roots.card = Fintype.card ι := by rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots, B.charpoly_natDegree_eq_dim]
  induction IsAlgClosed.splits p using Submonoid.closure_induction with
  | one => simp
  | mul _ _ _ _ a b => simp [a, b]
  | mem _ h =>
    obtain ⟨a, rfl⟩ | ⟨a, rfl⟩ := h
    · simp [Algebra.algebraMap_eq_smul_one, card]
    rw [show aeval B (X + C a) = -(Matrix.scalar ι (-a) - B) by rw [map_neg, map_add, aeval_X, aeval_C, neg_sub, sub_neg_eq_add]; rfl,
      Matrix.det_neg, ← Matrix.eval_charpoly, (IsAlgClosed.splits _).eval_eq_prod_roots_of_monic B.charpoly_monic, ← card,
      ← Multiset.prod_replicate, ← Multiset.map_const', ← Multiset.prod_map_mul]
    simp

end

variable {G : Type*} [Monoid G]

def Cyclic (φ : G → ℂ) : Prop := ∀ g, (fun k => φ (g ^ (k + 1))) ∈ sums

end GaussianFoundations.Motives.Induction
