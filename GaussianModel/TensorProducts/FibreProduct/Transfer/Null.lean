import GaussianModel.TensorProducts.FibreProduct.Transfer.SiuInequality

noncomputable section
namespace GaussianTensorProducts.Product.Transfer
open Grand Grand.Toric Grand.Place FormsAsCovers.Graph Filter Topology
open Chow (of map)

variable {E E' : Type} [AddCommGroup E] [AddCommGroup E'] {a d : ℕ} {f : E →+ E'} {Z : Numbers E (a + 1)} {Y : Numbers E' (d + 1)} {φ : ℕ → E}
  {D Q : Val E → ℝ} {Q' : Val E' → ℝ} {S : Set (Val E)} {S' : Set (Val E')}

def partialSum (φ : ℕ → E) (k : ℕ) (G : Val E) : ℝ := ∑ i ∈ .range k, |G (φ i)|

theorem isPolytope_partialSum (φ : ℕ → E) (k) : IsPolytope (partialSum φ k) := .fun_sum fun _ _ => isPolytope_abs _

variable [Module ℚ E] (s : SiuInequalityTransfer Z Y f) (big : ∃ A, IsFree A ∧ 0 < top Z A) (lives : LivesOn Z S) (j : IsMajorant Z a Q φ) (j' : IsMajorant Y d Q' (f ∘ φ))

omit [Module ℚ E] in
theorem livesOn_inter (h : LivesOn Z S) {ι : Type*} [Countable ι] {T : ι → ℕ → Val E → ℝ} (t : ∀ i k, IsToric (T i k)) (pos : 0 ≤ T)
    (null : ∀ i H, IsFree H → ∀ η > 0, ∃ k, Z.num (of (T i k) * H ^ a) ≤ η) : LivesOn Z {G ∈ S | ∀ i, ∀ η > 0, ∃ k, T i k G < η} := by
  cases isEmpty_or_nonempty ι
  · simpa using h
  obtain ⟨e, onto⟩ := exists_surjective_nat ι
  refine .of_prod rfl fun D toric z anti lim Δ p => tendsto_order.2
    ⟨fun _ l => .of_forall fun k => l.trans_le (Z.nonneg (z k) p), fun η η0 => ?_⟩
  have hH := free_of (.sum (s := .univ) fun i _ => p i)
  choose k small using fun n : ℕ => null (e n.unpair.1) _ hH (η / 2 / 2 / 2 ^ n) (by positivity)
  refine (h.eventually_lt toric anti (fun _ => t _ _) (fun _ => pos _ _) (pow_mem hH.nef a) small (hasSum_geometric_two' _) (fun G m u s v l => ?_)
    (half_lt_self η0)).mono fun k => ((under_sum p).le Z (z k)).trans_lt
  refine ((lim G ⟨m, onto.forall.2 fun i ε ε0 => ?_⟩).eventually_le_const ((s.nonneg fun _ => pos _ _ _).trans_lt l)).exists
  obtain ⟨n, l⟩ := (s.summable.tendsto_atTop_zero.eventually_lt_const ε0).exists_forall_of_atTop
  exact ⟨k (i.pair n), by simpa using l _ (Nat.right_le_pair i n)⟩

end GaussianTensorProducts.Product.Transfer
