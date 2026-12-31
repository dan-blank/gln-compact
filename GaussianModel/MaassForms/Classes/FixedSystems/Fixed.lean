import GaussianModel.MaassForms.Classes.Height
import GaussianModel.MaassForms.Classes.Product.Heights
import GaussianModel.MaassForms.RichFields.MixtureHeight
import GaussianModel.MaassForms.RichFields.SiteRelations
import GaussianModel.MaassForms.Variety.Degree.ProductDistribution
import GaussianModel.MaassForms.Variety.Hull.Mixture

noncomputable section
namespace Maass
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {ι : Type} {α : Type*} {X Y : Sys Ω} {N A K B : Ω.Sub Unit}

namespace Product
variable {V : Product Ω ι}

theorem Fixed.degree_nonneg (x : V.Fixed X) (i) : 0 ≤ (V.var i).degree X :=
  div_nonneg ((V.var i).ht_nonneg ((V.finiteHeight_iff₂.1 x.bdl).2 i)) X.rank_nonneg

theorem fixed_of_const (h : X.Over V.const V.const) : V.Fixed X := ⟨h.mono le_rfl V.const_le, V.finiteHeight_of_const₂ (V.const.inf h.source h.kernel)⟩

theorem degree_eq_zero {R : Set ι} {i} (h : X.Over V.const (V.fieldOn R)) (n : i ∉ R) : (V.var i).degree X = 0 := V.degree_of_notMem h n

@[simp] theorem Fixed.one : V.Fixed 1 := fixed_of_const .one
@[simp] theorem degree_one (i) : (V.var i).degree 1 = 0 := degree_eq_zero (R := ∅) .one id

private theorem mul_spec (x : V.Fixed X) (y : V.Fixed Y) :
    V.Fixed (X * Y) ∧ ∀ i, (V.var i).degree (X * Y) = (V.var i).degree X + (V.var i).degree Y := by
  obtain ⟨N, A, N', A', S, -, n, a, n', a', rfl, rfl⟩ := Sys.exists_pair X Y
  obtain ⟨c, f, p, b⟩ := V.fixed_sys.1 x
  obtain ⟨c', f', p', b'⟩ := V.fixed_sys.1 y
  simp only [sys_mul n a n' a', fixed_sys, Curve.Var.degree_sys, Degree.kernel_mul n a n' a', excess_inf_sup_of_on_compl₂ n a n' a']
  have B := V.FiniteHeight₂.sup (V.FiniteHeight₂.inf b (V.finiteHeight_of_const₂ c')) (V.FiniteHeight₂.inf (V.finiteHeight_of_const₂ c) b')
  refine ⟨⟨V.const.inf c c', V.field.sup f f', by positivity, B⟩, fun i => ?_⟩
  have v := V.isVar i; set h := V.height i
  have m := V.const_le c; have m' := V.const_le c'
  have s {N A : Ω.Sub Unit} (c : V.const N) (b : V.FiniteHeight₂ (N ⊓ A)) : IsSubbundlePair (h.emb (N ⊓ A)) (h.emb N) :=
    ⟨(v.bdl_iff b.1).2 ((V.finiteHeight_iff₂.1 b).2 i), (h.neutral c).1, h.emb.mono b.1 (V.const_le c) inf_le_left⟩
  have := Adds.ht_eq (adds_inf (s c b) (s c' b')
    (by sites [h.on m n, h.on m' n', h.on b.1 (Class.inf _ n a), h.on b'.1 (Class.inf _ n' a')]))
  rw [← h.emb.map_inf b.1 m', ← h.emb.map_inf m b'.1, ← h.emb.map_sup (V.field.inf b.1 m') (V.field.inf m b'.1),
    (Class.inf _ (h.neutral c) (h.neutral c')).2, (h.neutral c).2, (h.neutral c').2, v.ht_eq B.1, v.ht_eq b.1, v.ht_eq b'.1, h.emb.rk_eq m,
    h.emb.rk_eq m', h.emb.rk_eq b.1, h.emb.rk_eq b'.1, ← excess_eq_rank_sub_rank_inf₂, ← excess_eq_rank_sub_rank_inf₂] at this
  simp only [sub_zero] at this; rw [this]; field_simp

theorem Fixed.mul (x : V.Fixed X) (y : V.Fixed Y) : V.Fixed (X * Y) := (mul_spec x y).1
theorem degree_mul (x : V.Fixed X) (y : V.Fixed Y) (i) : (V.var i).degree (X * Y) = (V.var i).degree X + (V.var i).degree Y := (mul_spec x y).2 i

theorem Fixed.pow (x : V.Fixed X) (m : ℕ) : V.Fixed (X ^ m) := by
  induction m with
  | zero => simp
  | succ m h => exact pow_succ X m ▸ h.mul x

theorem degree_pow (x : V.Fixed X) (m : ℕ) (i) : (V.var i).degree (X ^ m) = m * (V.var i).degree X := by
  induction m with
  | zero => simp
  | succ m h => simp [pow_succ, degree_mul (x.pow m) x, h, add_mul]

theorem Fixed.prod {s : Finset α} {X : α → Sys Ω} (x : ∀ a ∈ s, V.Fixed (X a)) : V.Fixed (∏ a ∈ s, X a) :=
  s.prod_induction X V.Fixed (fun _ _ => .mul) .one x

theorem Fixed.sub (x : V.Fixed (sys N A)) (c : V.const K) (l : K ≤ N) (p : 0 < exc K A) : V.Fixed (sys K A) := by
  obtain ⟨-, f, -, b⟩ := V.fixed_sys.1 x
  exact V.fixed_sys.2 ⟨c, f, p, by simpa only [← inf_assoc, inf_of_le_left l] using V.FiniteHeight₂.inf (V.finiteHeight_of_const₂ c) b⟩

theorem Fixed.quot (x : V.Fixed (sys N A)) (b : V.FiniteHeight₂ B) (l : B ≤ N) (p : 0 < exc N (A ⊔ B)) : V.Fixed (sys N (A ⊔ B)) := by
  obtain ⟨c, f, -, a⟩ := V.fixed_sys.1 x
  exact V.fixed_sys.2 ⟨c, V.field.sup f b.1, p, inf_sup_assoc_of_le A l ▸ V.FiniteHeight₂.sup a b⟩

variable [Fintype α] {p : α → ℝ} {Z : α → Sys Ω}

end Product
end Maass
