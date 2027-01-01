import GaussianModel.Foundations.Lines.PolynomialModel.TensorPower
import GaussianModel.Foundations.Ultralimits.Sites

noncomputable section
namespace GaussianFoundations.Lines.Example
open Lin.Sub Filter Galois Nat
variable (K : Type) [Field K] {ι : Type} [Finite ι]

scoped instance instNeZeroNatFactorial (n : ℕ) : NeZero n ! := ⟨n.factorial_ne_zero⟩
scoped notation "𝒰" => hyperfilter ℕ

def field : Lin := (Ultra.exists_tensor 𝒰 fun n => lin K (Fin n !)).choose

instance : Tensor (field K) := (Ultra.exists_tensor 𝒰 fun n => lin K (Fin n !)).choose_spec.choose

def Λ : Ultra 𝒰 (fun n => lin K (Fin n !)) (field K) := (Ultra.exists_tensor 𝒰 fun n => lin K (Fin n !)).choose_spec.choose_spec.choose

instance : (Λ K).Termwise := (Ultra.exists_tensor 𝒰 fun n => lin K (Fin n !)).choose_spec.choose_spec.choose_spec
instance : Complete (field K) := (Λ K).complete

end GaussianFoundations.Lines.Example
