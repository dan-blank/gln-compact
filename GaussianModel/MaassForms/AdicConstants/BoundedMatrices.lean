import GaussianModel.MaassForms.AdicConstants.Chart
import GaussianModel.MaassForms.AdicConstants.Conditions

noncomputable section
namespace Maass.Adic
open Filter Topology Matrix GaussianFoundations Set Module
open Fintype (card)

variable {σ : Scale} {E : Type} [NontriviallyNormedField E] [IsUltrametricDist E] {ι : σ → Type} [∀ i, Fintype (ι i)]
  {Y Z : ∀ i, Submodule E (ι i → E)} {k : Lin} [Tensor k] (𝒜 : Adic σ E k) (R : Chart ι) {a b p : ∀ i, Matrix (ι i) (ι i) E} {x : Unit → k.M}

theorem image_of_indep {f : k.Map Unit Unit} {X : k.Sub Unit} (h : Indep f.graph X) : f.image X = f.range ⊓ X := by
  refine le_antisymm (le_inf (f.image_mono le_top) (Lin.Map.image_le_iff.2 fun x m => ?_)) fun y m => ?_
  · obtain ⟨z, n, rfl⟩ := (map_inf_pow h .fst).ge (x := x) (by simpa using m)
    have := Lin.Map.mem_graph.1 n.1
    simpa [this] using Lin.Sub.mem_pow.1 n.2 (.inr ())
  obtain ⟨x, -, rfl⟩ := Lin.Map.mem_image.1 m.1
  obtain ⟨z, m, e⟩ := (map_inf_pow h .snd).ge (x := f x) ⟨⟨Sum.elim x (f x), Lin.Map.mem_graph.2 rfl, by simp⟩, Lin.Sub.mem_pow.2 fun _ => m.2⟩
  exact Lin.Map.mem_image.2 ⟨_, Lin.Sub.mem_pow.1 m.2 (.inl ()), (Lin.Map.mem_graph.1 m.1).trans (by simpa using e)⟩

theorem op_eq (h : Bounded a) : 𝒜.op R a = 𝒜.act (R.kernel a) := by simp [op, h]

theorem op_eq_zero (h : ¬Bounded a) : 𝒜.op R a = 0 := by simp [op, h]

theorem op_null (h : Null fun i (p : ι i × ι i) => a i p.1 p.2) : 𝒜.op R a = 0 := (op_eq _ _ (bounded_iff.2 h.moderate)).trans (𝒜.act_null R h)

@[simp] theorem op_zero : 𝒜.op R (fun _ => 0) = 0 := op_null _ _ Null.zero

theorem op_mul (h : Bounded a) (h' : Bounded b) : (𝒜.op R fun i => a i * b i) = 𝒜.op R a * 𝒜.op R b := by
  rw [op_eq _ _ h, op_eq _ _ h', op_eq _ _ (h.mul h'), 𝒜.act_mul R h h']

@[simp] theorem image_top (a) : (𝒜.op R a).image (𝒜.top R) = (𝒜.op R a).range := by
  classical
  by_cases h : Bounded a
  · rw [top, ← Lin.Map.image_comp, ← Lin.Map.mul_eq_comp, ← op_mul _ _ h .one]; simp only [mul_one]
  · simp [op_eq_zero _ _ h]

section
variable [∀ i, DecidableEq (ι i)] {s t : ∀ i, Finset (ι i)}

@[simp] theorem bounded_coords (s : ∀ i, Finset (ι i)) : Bounded fun i => coords E (s i) :=
  .of_le_one fun _ _ _ => by rw [coords, diagonal_apply]; split_ifs <;> simp

end

end Maass.Adic
