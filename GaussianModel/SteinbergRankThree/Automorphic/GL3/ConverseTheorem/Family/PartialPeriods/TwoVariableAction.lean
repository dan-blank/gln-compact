import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Hecke
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.PartialPeriods.NewtonCompleteSymmetric
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.PartialPeriods.Coproduct

noncomputable section
namespace AutomorphicGLn.Family.Orthogonal
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic AutomorphicGLn.Converse MvPolynomial Finset
open scoped TensorProduct

variable {k : Type} [Field k] [NumberField k] {n r s : ℕ} {S : Set (Place k)} {v : Place k} {B : Poly k}

variable (r s S) in
def Two : Submodule ℂ (G k r → G k s → ℂ) where
  carrier := {Φ | ∀ v ∈ S, (∀ g, Fixed (congruence r {v} 0) (Φ · g)) ∧ ∀ h, Fixed (congruence s {v} 0) (Φ h)}
  zero_mem' := by simp [Fixed]
  add_mem' {Φ Ψ} h h' v hv := ⟨fun g a ha x => congrArg₂ (· + ·) ((h v hv).1 g a ha x) ((h' v hv).1 g a ha x),
    fun g a ha x => congrArg₂ (· + ·) ((h v hv).2 g a ha x) ((h' v hv).2 g a ha x)⟩
  smul_mem' c Φ h v hv := ⟨fun g a ha x => congrArg (c * ·) ((h v hv).1 g a ha x),
    fun g a ha x => congrArg (c * ·) ((h v hv).2 g a ha x)⟩

def leftEnd (B : Poly k) : Module.End ℂ (Two r s S) where
  toFun Φ := ⟨fun h g => act B (Φ.1 · g) h, fun v hv => ⟨fun g => fixed_act ((Φ.2 v hv).1 g) B,
    fun h a ha g => congrArg (act B · h) (funext fun h => (Φ.2 v hv).2 h a ha g)⟩⟩
  map_add' Φ Ψ := Subtype.ext (funext₂ fun h g => congrFun (act_add_right B (Φ.1 · g) (Ψ.1 · g)) h)
  map_smul' c Φ := Subtype.ext (funext₂ fun h g => congrFun (act_smul_right B (Φ.1 · g) c) h)

def rightEnd (B : Poly k) : Module.End ℂ (Two r s S) where
  toFun Φ := ⟨fun h => act B (Φ.1 h), fun v hv =>
    ⟨fun g a ha h => congrArg (act B · g) (funext fun g => (Φ.2 v hv).1 g a ha h), fun h => fixed_act ((Φ.2 v hv).2 h) B⟩⟩
  map_add' Φ Ψ := Subtype.ext (funext fun h => act_add_right B (Φ.1 h) (Ψ.1 h))
  map_smul' c Φ := Subtype.ext (funext fun h => act_smul_right B (Φ.1 h) c)

@[simp] theorem leftEnd_apply (Φ : Two r s S) : (leftEnd B Φ).1 = fun h g => act B (Φ.1 · g) h := rfl

@[simp] theorem rightEnd_apply (Φ : Two r s S) : (rightEnd B Φ).1 = fun h => act B (Φ.1 h) := rfl

end AutomorphicGLn.Family.Orthogonal
