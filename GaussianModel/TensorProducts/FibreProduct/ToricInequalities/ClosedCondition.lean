import GaussianModel.TensorProducts.FibreProduct.Rational
import GaussianModel.FormsAsCovers.SheafTests.FlatCoordinates.Main
import GaussianModel.FormsAsCovers.SheafTests.FlatCoordinates.AdelicFrames

noncomputable section
namespace GaussianTensorProducts.Product.Equation
open FormsAsCovers.Graph (IsDivisor)
open Grand Grand.Limit Filter Topology FormsAsCovers.Tests.Flat
open FormsAsCovers.Tube (age)

variable {n d : ℕ} {P : Type} [Divisors P] {l : Filter P} {s u : P → ℝ} {x : P} {c : P → Chain n}

structure Tends (l : Filter P) (s : P → ℝ) (x : P) : Prop where
  pos (p : P) : 0 < s p
  tendsto {u : P → ℝ} : IsDivisor u → Tendsto (fun p => s p * u p) l (𝓝 (u x))

theorem exists_tends {S : Set P} (h : ∀ u, IsDivisor u → 0 < u x → ∃ p ∈ S, 0 < u p) : ∃ l s, NeBot l ∧ S ∈ l ∧ Tends l s x := by
  let U := {u : P → ℝ // IsDivisor u ∧ 0 < u x}
  have one : U := ⟨majorant, .majorant, majorant_pos x⟩
  have : Nonempty U := ⟨one⟩
  refine ⟨⨅ u : U, 𝓟 {p ∈ S | 0 < u.1 p}, fun p => majorant x / majorant p, iInf_neBot_of_directed'
    (fun u v => ⟨⟨_, u.2.1.min v.2.1, lt_min u.2.2 v.2.2⟩, by simp +contextual⟩) fun u => principal_neBot_iff.2 (h _ u.2.1 u.2.2),
    mem_iInf_of_mem one fun _ => And.left, fun p => div_pos (majorant_pos x) (majorant_pos p), ?_⟩
  have key {u : P → ℝ} (d : IsDivisor u) (a) (lt : a < u x) : ∀ᶠ p in ⨅ u : U, 𝓟 {p ∈ S | 0 < u.1 p}, a < majorant x / majorant p * u p :=
    mem_iInf_of_mem ⟨_, (d.const_mul (majorant x)).sub (.const_mul .majorant a), by nlinarith [majorant_pos x]⟩ fun p m =>
      ((lt_div_iff₀ (majorant_pos p)).2 (sub_pos.1 m.2)).trans_eq (mul_div_right_comm ..)
  exact fun {_} d => tendsto_order.2 ⟨key d, fun a lt => by simpa using key d.neg _ (neg_lt_neg lt)⟩

theorem seen_std (c : Chain n) : seen c std = c := by
  simp [seen, tendsto_nhds_unique (tendsto_pure_nhds frame (std (n := n))) (tendsto_frame.mono_left (pure_le_nhds _)), Chain.join]

theorem covol_std : covol (std (n := n)) = 1 := by
  rw [covol, show Matrix.of (std (n := n)) = 1 by ext; simp [std, Matrix.one_eq_pi_single]]; simp

namespace Tends
variable (t : Tends l s x)
include t

theorem eventually_pos (d : IsDivisor u) (h : 0 < u x) : ∀ᶠ p in l, 0 < u p :=
  ((t.tendsto d).eventually_const_lt h).mono fun p k => pos_of_mul_pos_right k (t.pos p).le

theorem convexAt {Z} : ConvexAt Z u → Z ∈ l → x ∈ Z → Tendsto (fun p => s p * u p) l (𝓝 (u x))
  | ⟨_, c, e⟩, m, k => e k ▸ (t.tendsto c.isDivisor).congr' (mem_of_superset m fun _ m => congrArg _ (e m).symm)

theorem sharp [l.NeBot] (k : IsChains c) (z : ∀ᶠ p in l, (c p).z = 0) : (c x).z = 0 := (c x).z_nonneg.antisymm' <| not_lt.1 fun lt => by
  have d : IsDivisor fun p => (c p).anomaly 2 := .of_unit (k.unit _)
  obtain ⟨_, a, b⟩ := (z.and (t.eventually_pos (u := fun p => (c p).z)
    (((d.neg.max .zero).const_mul (Real.log 2)⁻¹).congr fun _ => by rw [Chain.z, inv_mul_eq_div]) lt)).exists
  exact b.ne' a

end Tends

end GaussianTensorProducts.Product.Equation
