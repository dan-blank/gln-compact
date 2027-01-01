import GaussianModel.MaassForms.Classes.FixedSystems.Fixed
import GaussianModel.MaassForms.Classes.Variety
import GaussianModel.MaassForms.Variety.IntersectionForm.ClassPolynomials
import GaussianModel.MaassForms.Variety.Volume.Main
import GaussianModel.MaassForms.Variety.Divisor.Petridis
import GaussianModel.MaassForms.Variety.IntersectionForm.Cycle
import GaussianModel.MaassForms.Variety.IntersectionForm.SharpSubvarieties

noncomputable section
namespace Maass
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology

namespace Products
variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] (𝓥 : Products Ω ι)
  {X Y : ∀ n, Sys (Ω n)} {N A : ∀ n, (Ω n).Sub Unit} {a : ι → ℝ} {k : I → ℕ}

def height (X : ∀ n, Sys (Ω n)) (i : ι) (n : I) : ℝ := ((𝓥.term n).var i).degree (X n) / 𝓥.unit n

structure Bounded (X : ∀ n, Sys (Ω n)) : Prop where
  fixed : ∀ᶠ n in 𝓥.𝒰, (𝓥.term n).Fixed (X n)
  le (i) : ∃ C, ∀ᶠ n in 𝓥.𝒰, 𝓥.height X i n ≤ C

variable {𝓥}

theorem rational_iff_moves (o : 𝓥.out.Over fun n => sys (N n) (A n)) :
    (𝓥.out.Rational (fun n => sys (N n) (A n)) ∧ ∀ i, 𝓥.out.deg (fun n => sys (N n) (A n)) i ≤ a i) ↔ ∀ i, ∀ ε > 0, ∀ᶠ n in 𝓥.𝒰,
      ∃ B, ((𝓥.term n).var i).Subbundle₃ B ∧ dist B (N n ⊓ A n) ≤ ε * exc (N n) (A n) ∧ (𝓥.term n).ht i B ≤ (a i + ε) * 𝓥.unit n * exc (N n) (A n) := by
  refine (Varieties.rational_iff_moves o).trans (forall₃_congr fun i ε _ => eventually_congr (o.mono fun n o => ?_))
  have v := (𝓥.term n).isVar i
  obtain ⟨c, f, -⟩ := Sys.over_sys.1 o
  have m := (𝓥.term n).field.inf ((𝓥.term n).const_le c) f
  refine ⟨fun ⟨B, b, d, h⟩ => ?_, fun ⟨B, b, d, h⟩ => ?_⟩
  · obtain ⟨B, f, rfl⟩ := v.surjective B
    exact ⟨B, (v.bdl_iff f).1 b, (((𝓥.term n).height i).emb.dist_eq f m).ge.trans d, (v.ht_eq f).ge.trans h⟩
  · have f : (𝓥.term n).field B := (𝓥.term n).var_field i ▸ b.1
    exact ⟨_, (v.bdl_iff f).2 b, (((𝓥.term n).height i).emb.dist_eq f m).le.trans d, (v.ht_eq f).le.trans h⟩

@[simp] theorem height_one (i) : 𝓥.height 1 i = fun _ => 0 := by ext; simp [height]

theorem height_mul {n} (x : (𝓥.term n).Fixed (X n)) (y : (𝓥.term n).Fixed (Y n)) (i) : 𝓥.height (X * Y) i n = 𝓥.height X i n + 𝓥.height Y i n := by
  simp [height, Product.degree_mul x y, add_div]

namespace Bounded

theorem tendsto (x : 𝓥.Bounded X) (i) : Tendsto (𝓥.height X i) 𝓥.𝒰 (𝓝 (𝓥.out.lim (𝓥.height X i))) :=
  let ⟨_, l⟩ := x.le i
  𝓥.out.tendsto_lim ((x.fixed.mono fun n x => div_nonneg (x.degree_nonneg i) (𝓥.unit_pos n).le).and l)

theorem of_tendsto (f : ∀ᶠ n in 𝓥.𝒰, (𝓥.term n).Fixed (X n)) (t : ∀ i, Tendsto (𝓥.height X i) 𝓥.𝒰 (𝓝 (a i))) : 𝓥.Bounded X :=
  ⟨f, fun i => ⟨_, (t i).eventually_le_const (lt_add_one _)⟩⟩

private theorem spec (x : 𝓥.Bounded X) : 𝓥.out.Rational X ∧ ∀ i, 𝓥.out.deg X i ≤ 𝓥.out.lim (𝓥.height X i) := by
  have := rational_iff_moves (𝓥 := 𝓥) (N := fun n => (X n).source) (A := fun n => (X n).kernel) (a := fun i => 𝓥.out.lim (𝓥.height X i))
  simp only [Sys.sys_source] at this
  refine (this (x.fixed.mono fun _ x => x.over)).2 fun i ε e => ?_
  filter_upwards [x.fixed, (x.tendsto i).eventually_le_const (lt_add_of_pos_right _ e)] with n x l
  exact ⟨_, ((𝓥.term n).finiteHeight_iff₂.1 x.bdl).2 i, by simp [e], (div_le_iff₀ x.over.pos).1 ((div_le_iff₀ (𝓥.unit_pos n)).1 l)⟩

theorem rational (x : 𝓥.Bounded X) : 𝓥.out.Rational X := x.spec.1
theorem tendsto_mul (x : 𝓥.Bounded X) (y : 𝓥.Bounded Y) {i a b} (s : Tendsto (𝓥.height X i) 𝓥.𝒰 (𝓝 a)) (t : Tendsto (𝓥.height Y i) 𝓥.𝒰 (𝓝 b)) :
    Tendsto (𝓥.height (X * Y) i) 𝓥.𝒰 (𝓝 (a + b)) :=
  (s.add t).congr' (by filter_upwards [x.fixed, y.fixed] with n x y using (height_mul x y i).symm)

@[simp] theorem one : 𝓥.Bounded 1 := ⟨by simp, fun _ => ⟨0, by simp⟩⟩

theorem mul (x : 𝓥.Bounded X) (y : 𝓥.Bounded Y) : 𝓥.Bounded (X * Y) :=
  of_tendsto (by filter_upwards [x.fixed, y.fixed] with n x y using x.mul y) fun i => x.tendsto_mul y (x.tendsto i) (y.tendsto i)

theorem pow (x : 𝓥.Bounded X) (m : ℕ) : 𝓥.Bounded (X ^ m) := by
  induction m with
  | zero => simp
  | succ m h => exact pow_succ X m ▸ h.mul x

theorem prod {α : Type*} {s : Finset α} {X : α → ∀ n, Sys (Ω n)} (x : ∀ a ∈ s, 𝓥.Bounded (X a)) : 𝓥.Bounded (∏ a ∈ s, X a) :=
  s.prod_induction X 𝓥.Bounded (fun _ _ => mul) one x

end Bounded

namespace Tight

theorem bounded (x : 𝓥.Tight X) : 𝓥.Bounded X := .of_tendsto x.fixed x.tendsto
@[simp] theorem one : 𝓥.Tight 1 := ⟨by simp, by simp, by simp⟩

theorem mul (x : 𝓥.Tight X) (y : 𝓥.Tight Y) : 𝓥.Tight (X * Y) :=
  ⟨x.rational.mul y.rational, (x.bounded.mul y.bounded).fixed, fun i =>
    Varieties.deg_mul x.rational y.rational i ▸ x.bounded.tendsto_mul y.bounded (x.tendsto i) (y.tendsto i)⟩

theorem pow (x : 𝓥.Tight X) (m : ℕ) : 𝓥.Tight (X ^ m) := by
  induction m with
  | zero => simp
  | succ m h => exact pow_succ X m ▸ h.mul x

end Tight
end Products

namespace Product
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {ι : Type} [Fintype ι] {V : Product Ω ι} {X Y : Sys Ω}

theorem Fixed.bounded (x : V.Fixed X) : V.products.Bounded fun _ => X :=
  ⟨.of_forall fun _ => x, fun i => ⟨(V.var i).degree X / 1, .of_forall fun _ => le_rfl⟩⟩

theorem Fixed.rational (x : V.Fixed X) : V.family.Rational fun _ => X := x.bounded.rational

@[simp] theorem height_products (X : Sys Ω) (i) : V.products.height (fun _ => X) i = fun _ => (V.var i).degree X :=
  funext fun _ => div_one ((V.var i).degree X)

@[simp] theorem cls_one : V.cls 1 = 0 := Varieties.cls_one
end Product
end Maass
