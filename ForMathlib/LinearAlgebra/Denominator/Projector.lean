import ForMathlib.LinearAlgebra.BaseChange.MatrixSpan
import ForMathlib.LinearAlgebra.Spectrum.Real
import ForMathlib.LinearAlgebra.PositiveForm.WeaklyReduced
import ForMathlib.LinearAlgebra.MatrixPolynomial
import ForMathlib.LinearAlgebra.Rank.Factorisation
import ForMathlib.Compatibility02.LemmasPart02
later_mathlib

noncomputable section

open Submodule

namespace Matrix

variable {ι κ R K : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

section Ring

variable [CommRing R] {G : Matrix ι ι R} {G' : Matrix κ κ R} {U : Submodule R (ι → R)}
  {U' : Submodule R (κ → R)} {a : ι → R}

variable (G U) in
def perp : Submodule R (ι → R) := G.toBilin'.orthogonal U

theorem mem_perp : a ∈ G.perp U ↔ ∀ x ∈ U, x ⬝ᵥ G *ᵥ a = 0 := by
  simp [perp, toBilin'_apply']

omit [DecidableEq κ] in
theorem mem_perp_range {B : Matrix ι κ R} : a ∈ G.perp B.mulVecLin.range ↔ (Bᵀ * G) *ᵥ a = 0 := by
  simp [mem_perp, ← dotProduct_eq_zero_iff, ← mulVec_mulVec, mulVec_transpose, ← dotProduct_mulVec,
    dotProduct_comm (G *ᵥ a)]

theorem mulVec_mem_perp {A : Matrix κ ι R} {A' : Matrix ι κ R} (adjoint : G' * A = A'ᵀ * G)
    (maps : ∀ x ∈ U', A' *ᵥ x ∈ U) (ha : a ∈ G.perp U) : A *ᵥ a ∈ G'.perp U' :=
  mem_perp.2 fun x hx ↦ by
    rw [mulVec_mulVec, adjoint, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose,
      mem_perp.1 ha _ (maps x hx)]

variable (G U) in
abbrev NondegenerateOn : Prop := Disjoint U (G.perp U)

end Ring

section Field

variable [Field K] {G : Matrix ι ι K} {G' : Matrix κ κ K} {U : Submodule K (ι → K)}
  {U' : Submodule K (κ → K)} {a x : ι → K} (L : Type)

variable (G U) in
theorem perp_piBaseChange [CommRing L] [Algebra K L] :
    (G.map (algebraMap K L)).perp (U.piBaseChange L) = (G.perp U).piBaseChange L := by
  obtain ⟨B, rfl⟩ := exists_range_mulVecLin_eq U
  have kernel : G.perp B.mulVecLin.range = (Bᵀ * G).mulVecLin.ker :=
    Submodule.ext fun _ ↦ mem_perp_range
  rw [kernel, piBaseChange_range, piBaseChange_ker, Matrix.map_mul]
  exact Submodule.ext fun _ ↦ mem_perp_range

variable [Field L] [Algebra K L]

theorem nondegenerateOn_piBaseChange_iff :
    (G.map (algebraMap K L)).NondegenerateOn (U.piBaseChange L) ↔ G.NondegenerateOn U := by
  simp only [NondegenerateOn, perp_piBaseChange, disjoint_iff_inf_le, ← piBaseChange_inf]
  rw [← piBaseChange_bot (K := K), piBaseChange_le_piBaseChange_iff]

alias ⟨_, NondegenerateOn.piBaseChange⟩ := nondegenerateOn_piBaseChange_iff

namespace NondegenerateOn

variable (hU : G.NondegenerateOn U)
include hU

theorem isCompl : IsCompl U (G.perp U) :=
  ⟨hU, codisjoint_iff.2 <| eq_top_of_disjoint _ _
    (le_self_add.trans (G.toBilin'.finrank_add_finrank_orthogonal' U).ge) hU⟩

variable {B : Matrix ι κ K} (injective : Function.Injective B.mulVec)
    (range_eq : B.mulVecLin.range = U)
include injective range_eq

end NondegenerateOn

end Field

variable {U V : Submodule ℚ (ι → ℚ)} {σ : GrowthScale} {s : ℕ}

variable {G : Matrix ι ι ℚ} {Q : Matrix ι ι ℝ}

structure SharesOrthogonalComplement (G : Matrix ι ι ℚ) (Q : Matrix ι ι ℝ)
    (U : Submodule ℚ (ι → ℚ)) : Prop where
  posDef : Q.PosDef
  perp_le : (G.map (↑)).perp U.realSpan ≤ Q.perp U.realSpan

theorem PosDef.nondegenerateOn (hQ : Q.PosDef) (W : Submodule ℝ (ι → ℝ)) : Q.NondegenerateOn W :=
  disjoint_def.2 fun x hx perp ↦ hQ.eq_zero_of_dotProduct_mulVec_self_eq_zero (mem_perp.1 perp x hx)

theorem PosDef.isSemisimple (hQ : Q.PosDef) {A B : Matrix ι ι ℝ} (adjoint : Q * A = Bᵀ * Q)
    (mem : B ∈ Algebra.adjoin ℝ {A}) : Module.End.IsSemisimple A.mulVecLin := by
  refine Module.End.isSemisimple_iff.2 fun W stable ↦ ⟨Q.perp W, ?_, (hQ.nondegenerateOn W).isCompl⟩
  rw [Module.End.mem_invtSubmodule_iff_forall_mem_of_mem] at stable ⊢
  exact fun _ ↦ mulVec_mem_perp adjoint (mulVec_mem_of_mem_adjoin mem (by simpa using stable))

namespace SharesOrthogonalComplement

variable (hU : G.SharesOrthogonalComplement Q U)
include hU

theorem nondegenerateOn : G.NondegenerateOn U :=
  (nondegenerateOn_piBaseChange_iff ℝ).1 ((hU.posDef.nondegenerateOn _).mono_right hU.perp_le)

end SharesOrthogonalComplement

end Matrix
