import AnabelianGeometry.Foundations.Statements.PurityGLn.PureRoots
import AnabelianGeometry.Foundations.LFunctions.ProductFormula.RootsAtPlace
import AnabelianGeometry.Foundations.GaloisRepresentations.CompactMatrixGroups.Main
import AnabelianGeometry.Foundations.Valuations.FundamentalIdentity.Main02
noncomputable section
open Classical Polynomial Kronecker
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
open HE HR KroneckerEigenvalues ProductFormulaPart04 ProductFormulaPart05 CongruenceComparison RootsAtPlace RankOneTwistsMain FunctionFieldLFunctionRoots
variable {l r : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K]
theorem hm_top_galoisRep_val (σ : PurityGeneralLinear.Gal K l r) : IsMultiplicativeOn₄ ⊤ fun g => (σ.ρ g).val := ⟨by simp, fun a _ b _ => by simp⟩
theorem iv_unique {p f : ℕ} (hB : IsFunctionFieldCharPrimeToEll l p ka K) (σ : PurityGeneralLinear.Gal K l r) {x : P ka K} {s₀ : ClosureValuationSubring K} {Y Z} (h : IsInertiaInvariantRoots p ⊤ (fun g => (σ.ρ g).val) s₀ Y)
    (hb : ∀ s : ClosureValuationSubring K, below s = x.1 → (∃ g, act g s = s₀) ∧ dg p ⊤ s = f ∧ ∀ g, FrobAt g s ↔ Fr p g s f) (hZ : σ.HasInertiaInvariantRoots x Z) : Z = Y := by
  obtain ⟨s, g, hs, hg, k, b, M, h1, h2, h3, rfl⟩ := hZ
  obtain ⟨⟨c, rfl⟩, a2, a3⟩ := hb s hs
  have st : s ≠ ⊤ := nt (hs ▸ x.2.2)
  refine uq h (mv (H := ⊤) hB isOpen_univ (hm_top_galoisRep_val σ) st ⟨k, b, M, h1, fun v => (h2 v).trans (by simp), ?_, rfl⟩ trivial)
  have i := dif hB ((a3 g).1 hg) (a2 ▸ (lo (H := ⊤) hB isOpen_univ st).2)
  refine Eq.trans (Matrix.ext_iff_mulVec.2 fun v => ?_) h3
  have := (h2 _).1 ⟨v, rfl⟩ _ i
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  conv_rhs => rw [← this, Matrix.mulVec_mulVec, ← Units.val_mul, ← map_mul, inv_mul_cancel_left]
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
