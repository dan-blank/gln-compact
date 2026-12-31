import GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LimitSheaf.Dimension.Lemmas
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Complex.Module
noncomputable section
namespace SteinbergRankThree.Isogeny.Limit
open Module Submodule
variable {R H X Y : Type} [Ring R] [AddCommGroup H] [Module R H] [Module ℂ H] {E F : Submodule ℂ (X → ℂ)} {Φ : X → H} {α : Sort*}

variable (R H) in
def tensor (E : Submodule ℂ (X → ℂ)) : Submodule R (X → H) := span R {Φ | ∃ g ∈ E, ∃ v : H, Φ = fun x => g x • v}

theorem smul_mem_tensor {g} (m : g ∈ E) (v : H) : (fun x => g x • v) ∈ tensor R H E := subset_span ⟨g, m, v, rfl⟩

theorem tensor_le {A} : tensor R H E ≤ A ↔ ∀ g ∈ E, ∀ v : H, (fun x => g x • v) ∈ A :=
  ⟨fun h _ m v => h (smul_mem_tensor m v), fun h => span_le.2 fun _ ⟨g, m, v, e⟩ => e ▸ h g m v⟩

@[gcongr] theorem tensor_mono (h : E ≤ F) : tensor R H E ≤ tensor R H F := tensor_le.2 fun _ m => smul_mem_tensor (h m)

@[simp] theorem tensor_bot : tensor R H (⊥ : Submodule ℂ (X → ℂ)) = ⊥ := eq_bot_iff.2 (tensor_le.2 (by simp [funext_iff]; simp +contextual))

theorem eq_of_duals {v w : H} (h : ∀ l : Dual ℂ H, l v = l w) : v = w := eval_apply_injective ℂ (LinearMap.ext h)

theorem exists_sum_of_duals {n} (b : Basis (Fin n) ℂ E) (h : ∀ l : Dual ℂ H, l ∘ Φ ∈ E) : ∃ v : Fin n → H, Φ = ∑ i, fun x => (b i).1 x • v i := by
  have t := span_flip_eq_top_iff_linearIndependent.2 (b.linearIndependent.map' E.subtype E.ker_subtype)
  choose c e using fun i => Finsupp.mem_span_range_iff_exists_finsupp.1 (t.ge (mem_top (x := Pi.single i 1)))
  have k (i) : (∑ x ∈ (c i).support, c i x • LinearMap.proj x) ∘ₗ E.subtype = b.coord i := b.ext fun j => by
    simpa [Finsupp.sum, flip, Pi.single_apply, Finsupp.single_apply] using congrFun (e i) j
  refine ⟨fun i => ∑ x ∈ (c i).support, c i x • Φ x, funext fun x => eq_of_duals fun l => ?_⟩
  have := congrArg (fun g : E => g.1 x) (b.sum_repr ⟨_, h l⟩).symm
  simp only [← b.coord_apply, ← k] at this
  simpa [mul_comm] using this

variable [Algebra ℂ R] [IsScalarTower ℂ R H]

theorem dual_mem_of_tensor (m : Φ ∈ tensor R H E) (l : Dual ℂ H) : l ∘ Φ ∈ E := by
  induction m using span_induction generalizing l with
  | mem _ m => obtain ⟨g, m, v, rfl⟩ := m; convert E.smul_mem (l v) m using 1; ext; simp [mul_comm]
  | zero => convert E.zero_mem; ext; simp
  | add f g _ _ a b => convert add_mem (a l) (b l); ext; simp
  | smul r g _ a => exact a (l ∘ₗ DistribSMul.toLinearMap ℂ H r)

theorem mem_tensor [FiniteDimensional ℂ E] : Φ ∈ tensor R H E ↔ ∀ l : Dual ℂ H, l ∘ Φ ∈ E := ⟨dual_mem_of_tensor, fun h => by
  obtain ⟨v, rfl⟩ := exists_sum_of_duals (finBasis ℂ E) h
  exact sum_mem fun i _ => smul_mem_tensor (Subtype.prop _) _⟩

@[simp] theorem tensor_top [Finite X] : tensor R H (⊤ : Submodule ℂ (X → ℂ)) = ⊤ := by ext; simp [mem_tensor]

variable [HasDim R]

theorem dim_tensor (E : Submodule ℂ (X → ℂ)) [FiniteDimensional ℂ E] : dim (tensor R H E) = finrank ℂ E * dim (⊤ : Submodule R H) := by
  let b := finBasis ℂ E
  let L : (Fin (finrank ℂ E) → H) →ₗ[R] X → H := .pi fun x => ∑ i, (b i).1 x • .proj i
  have e (v) : L v = ∑ i, fun x => (b i).1 x • v i := by ext; simp [L]
  have : tensor R H E = Submodule.map L ⊤ := le_antisymm
    (fun Φ m => (exists_sum_of_duals b (dual_mem_of_tensor m)).imp fun v k => ⟨trivial, (e v).trans k.symm⟩)
    (by rintro _ ⟨v, -, rfl⟩; rw [e]; exact sum_mem fun i _ => smul_mem_tensor (Subtype.prop _) _)
  rw [this, dim_map_eq, ← pi_top .univ, dim_pi]
  · simp
  refine fun v _ z => funext fun i => eq_of_duals fun l => ?_
  simpa using Fintype.linearIndependent_iff.1 (b.linearIndependent.map' E.subtype E.ker_subtype) (l ∘ v)
    (funext fun x => by simpa [e, mul_comm] using congrArg l (congrFun z x)) i

theorem realDim_tensor (E : Submodule ℂ (X → ℂ)) [FiniteDimensional ℂ E] : realDim (tensor R H E) = finrank ℂ E * realDim (⊤ : Submodule R H) := by
  simp [realDim, dim_tensor]

instance [FiniteDimensional ℂ E] [FinMod R H] : FinDim (tensor R H E) := ⟨by rw [dim_tensor]; exact ENNReal.mul_ne_top (by simp) (by simp)⟩
