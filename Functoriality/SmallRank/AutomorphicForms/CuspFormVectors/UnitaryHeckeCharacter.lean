import Functoriality.SmallRank.Statements.CuspForms.Converses
import Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.UnipotentRadical
section
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace RamanujanSelberg
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
namespace CuspFormWellDefinedness
variable {F : Type} [Field F] [NumberField F]
theorem comm1 {A : Type} [CommRing A] (a b : GL (Fin 1) A) : a * b = b * a := by
  apply Units.ext; ext i j
  have hi : i = 0 := Subsingleton.elim _ _
  have hj : j = 0 := Subsingleton.elim _ _
  subst hi hj
  simp [Matrix.mul_apply, mul_comm]
theorem det_blockScalarDiagonal_rankOne {A : Type} [CommRing A] (z : Aˣ) : GeneralLinearGroup.det (blockScalarDiagonal 1 z : GL (Fin 1) A) = z := by
  apply Units.ext
  show (diagonal fun a : Fin 1 => if a.val < 1 then (z : A) else 1).det = z
  simp
theorem hecke1 (v : Pl F) (t : GL (Fin 1) (v.adicCompletion F)) (φ : G F 1 → ℂ)
    (h : ∀ k ∈ KO v 1, ∀ g, φ (g * finitePlaceEmbedding v k) = φ g) (g : G F 1) : hecke v t φ g = φ (g * finitePlaceEmbedding v t) := by
  have ho : MulAction.orbit (KO v 1) (t : _ ⧸ KO v 1) = {(t : _ ⧸ KO v 1)} := by
    ext y
    simp only [MulAction.mem_orbit_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨k, rfl⟩
      show ((k.1 * t : GL (Fin 1) _) : _ ⧸ KO v 1) = t
      rw [comm1, QuotientGroup.eq]
      simpa using k.2
    · rintro rfl
      exact ⟨1, one_smul _ _⟩
  unfold hecke
  rw [ho, finsum_mem_singleton]
  have e : t⁻¹ * (t : _ ⧸ KO v 1).out ∈ KO v 1 := by
    rw [← QuotientGroup.eq, QuotientGroup.out_eq']
  have := h _ e (g * finitePlaceEmbedding v t)
  rw [← this, map_mul, map_inv]
  · congr 1
    simp [mul_assoc]
end CuspFormWellDefinedness
end RamanujanSelberg
end
end
