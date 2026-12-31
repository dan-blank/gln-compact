import GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Statement
import GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Homogeneity
import GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Scaling

namespace FormsAsCovers.Summit.Exact
open Filter Topology FormsAsCovers.Near FormsAsCovers.Tests FormsAsCovers.Tests.Space FormsAsCovers.Tests.Sheaves
open FormsAsCovers.Near.Copy (whole)
open Grand.Limit (Divisors IsConvex units)
open MvPolynomial (rename)
variable {P Y : Type} {T : Sheaves Y} {z Q C u : Y → ℝ} {θ θ' ξ ξ' : Tests.Poly Y} {a b c : ℝ}

theorem NormNear.square (h : NormNear T Q C (θ - θ') a) (k : NormNear T Q C (ξ - ξ') b) (x : NormNear T Q Q ξ c) (y : NormNear T Q Q θ' c) :
    NormNear T Q C (θ * ξ - θ' * ξ') ((a + b) * c) := fun _ _ _ t n => by
  rw [show θ * ξ - θ' * ξ' = (θ - θ') * ξ + (ξ - ξ') * θ' by ring, map_add, LinearMap.add_apply, op_mul, op_mul]
  exact ((h (thick_top.exists_op t ξ).choose_spec (x t n)).add (k (thick_top.exists_op t θ').choose_spec (y t n))).of_le (by linarith)

variable [Divisors P] [Divisors Y]

variable {n l d : ℕ} [Grand.HasField n] {pr : P → Graph.Pair n} {z V Q : P → ℝ} {graph : P → ℂ} {β : ℂ} {w ε : ℝ} {θ : ℕ → Tests.Poly (P × ℝ)} {H : P × ℝ → ℝ} {κ : TheoryConstantsCost}

theorem scale_moved [IsPrincipalIdealRing (NumberField.RingOfIntegers (Grand.Fld n))] [NeZero n] {p q : Graph.Pair n} {g : GL (Fin n) Grand.𝔸} (L : ℝ) (c : q.chain = g • p.chain)
    (e : q.det = p.det) : (scale L q).chain = g • (scale L p).chain ∧ (scale L q).det = (scale L p).det := by
  refine ⟨?_, congrArg (fun c : Grand.Chain (Graph.base n) => shrink (Graph.base n) L • c) e⟩
  change (shrink n L).1 • q.chain = g • (shrink n L).1 • p.chain
  rw [c, smul_smul, smul_smul]
  exact congrArg (· • p.chain) (Commute.inv_left (a := Tests.Global.adelic _) (Units.ext (Matrix.ext fun i j => by
    ext1 <;> simp [Matrix.mul_apply, Prod.fst_sum, Prod.snd_sum, Tests.Global.adelic_apply, FormsAsCovers.Summit.Exact.scalar, Matrix.algebraMap_matrix_apply, Matrix.one_apply,
      apply_ite Subtype.val, mul_comm]))).eq

end FormsAsCovers.Summit.Exact
