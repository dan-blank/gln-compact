import GaussianModel.FormsAsCovers.ShtukaSquare.Smooth.ColumnModules
import GaussianModel.FormsAsCovers.ShtukaSquare.Smooth.TranslateMeans
import GaussianModel.FormsAsCovers.ShtukaSquare.Flatness.Generators

noncomputable section
namespace FormsAsCovers.Blur
open GaussianFoundations.Laurent QuaternionForms Submodule
open scoped ENNReal

variable {R 𝔾 Ω I : Type} [Sections R] [Group 𝔾] [MulSemiringAction 𝔾 R] [Fintype Ω] [Fintype I] [DecidableEq I] {E : I → I → R} {n : Ω → R}

variable (I) in
theorem exists_passing [Nonempty I] {F : Set R} (c : F.Countable) :
    ∃ E : I → I → R, Hall.IsUnits E ∧ (∀ i j, E i j ∈ consts R) ∧ ∀ s ∈ F, ∀ i j, Commute s (E i j) := by
  have := c.to_subtype
  obtain ⟨S, c, l⟩ := exists_lies fun f : F => f.1
  obtain ⟨E, u, h⟩ := exists_const_units R I c
  exact ⟨E, u, fun i j => (h i j).1, fun s m i j => ((l.apply ⟨s, m⟩).apart (h i j).2 disjoint_compl_right).comm⟩

def packed (E : I → I → R) (α : Ω ↪ I) (j : I) (n : Ω → R) : R := ∑ ω, E (α ω) j * n ω

namespace Space
variable (Y : Space R) (α : Ω ↪ I) (o : I) {X : Submodule Y.Λ Y.Amb} {A B : Submodule Y.Λ (Ω → Y.Amb)}

def pack (E : I → I → R) : (Ω → Y.Amb) →ₗ[Y.Λ] Y.Amb := ∑ ω, Y.act (E (α ω) o) ∘ₗ .proj ω

omit [Fintype I] [DecidableEq I] in
theorem pack_apply (ξ) : Y.pack α o E ξ = ∑ ω, E (α ω) o • ξ ω := by simp [pack]

variable {Y}

def Stable {V : Type} [AddCommGroup V] [Module Y.Λ V] [Module R V] [SMulCommClass R Y.Λ V] (E : I → I → R) (A : Submodule Y.Λ V) : Prop :=
  ∀ i j, A ≤ A.comap (DistribSMul.toLinearMap Y.Λ V (E i j))

section
omit [Fintype I] [DecidableEq I] [Fintype Ω]

theorem Stable.iSup {κ : Sort*} {A : κ → Submodule Y.Λ (Ω → Y.Amb)} (h : ∀ k, Stable E (A k)) : Stable E (⨆ k, A k) :=
  fun i j => iSup_le fun k => (h k i j).trans (comap_mono (le_iSup A k))

theorem Stable.column (h : Stable E X) (c : ∀ ω i j, Commute (n ω) (E i j)) : Stable E (X.map (column _ _ n)) := by
  rintro i j _ ⟨ξ, m, rfl⟩; exact ⟨_, h i j m, funext fun ω => by simp [← mul_smul, (c ω i j).eq]⟩

end

variable (u : Hall.IsUnits E)
include u

theorem len_pack (a : Stable E A) (b : Stable E B) : Y.G A B = Fintype.card I * Y.G (A.map (Y.pack α o E)) (B.map (Y.pack α o E)) := by
  classical
  let Ψ : (Ω → Y.Amb) →ₗ[Y.Λ] I → Y.Amb := .pi fun j => Y.pack α j E
  have inj : Function.Injective Ψ := Function.LeftInverse.injective (g := fun η ω => ∑ j, E j (α ω) • η j) fun ξ => funext fun ω => by
    simp [Ψ, pack_apply, Finset.smul_sum, ← mul_smul, u.mul, ← Finset.sum_smul, u.sum]
  have this {A : Submodule Y.Λ (Ω → Y.Amb)} (a : Stable E A) : A.map Ψ = .pi .univ fun _ => A.map (Y.pack α o E) := by
    refine le_antisymm (map_le_iff_le_comap.2 fun ξ m j _ => ⟨_, a o j m, by simp [Ψ, pack_apply, ← mul_smul, u.mul]⟩) fun η m => ?_
    choose ξ m e using fun j => m j trivial
    refine ⟨∑ j, E j o • ξ j, sum_mem fun j _ => a j o (m j), funext fun j => ?_⟩
    simp [Ψ, ← e, pack_apply, ← mul_smul, u.mul]
  rw [← Y.G.map_eq inj, this a, this b]; simp

theorem times_packed (h : Stable E X) (c : ∀ ω i j, Commute (n ω) (E i j)) (j) : Y.times (packed E α j n) X = (X.map (column _ _ n)).map (Y.pack α o E) := by
  have le (i j) : Y.times (packed E α j n) X ≤ Y.times (packed E α i n) X := Y.times_le.2 fun ξ m =>
    ⟨_, h i j m, by simp [← mul_smul, packed, Finset.sum_mul, mul_assoc, (c _ i j).eq, u.mul']⟩
  rw [(le o j).antisymm (le j o), ← map_comp, times]
  congr 1; ext; simp [packed, pack_apply, Finset.sum_smul, mul_smul]

theorem times_sum_packed {γ : Type} [Fintype γ] (β : γ ↪ I) {n : γ → Ω → R} (h : Stable E X) (c : ∀ k ω i j, Commute (n k ω) (E i j)) :
    Y.times (∑ k, packed E α (β k) (n k)) X = ⨆ k, (X.map (column _ _ (n k))).map (Y.pack α o E) := by
  classical
  simp only [← fun k => times_packed α o u h (c k) (β k)]
  refine le_antisymm (Y.times_le.2 fun ξ m => ?_) (iSup_le fun k => Y.times_le.2 fun ξ m => ⟨_, h (β k) (β k) m, ?_⟩)
  · rw [Finset.sum_smul]; exact sum_mem fun k _ => mem_iSup_of_mem k ⟨ξ, m, rfl⟩
  · simp [← mul_smul, packed, Finset.sum_mul, mul_assoc, (c _ _ _ _).eq, u.mul']

end Space

theorem spanOf_map {R Λ V 𝔻 Ω : Type} [Ring R] [Ring Λ] [AddCommGroup V] [Module R V] [Module Λ V] [SMulCommClass R Λ V] [AddCommGroup 𝔻]
    (Γ : 𝔻 → Submodule Λ V) (φ : R → R) (𝓢 : Set (𝔻 × (Ω → R))) (D) :
    spanOf Γ (mapColumns φ 𝓢) D = ⨆ p : 𝓢, (Γ (D - p.1.1)).map (column Λ V fun ω => φ (p.1.2 ω)) := by rw [spanOf, mapColumns, iSup_image, iSup_subtype]

@[simp] theorem mapColumns_one {𝔻 Ω : Type} (𝓢 : Set (𝔻 × (Ω → R))) : mapColumns (fun s => s) 𝓢 = 𝓢 := Set.image_id' _

variable {Y : Geometry R} {C t T r ε : ℝ} (sym : Y.Symmetric 𝔾) (strong : Y.Strong 𝔾) (hom : Y.Uniform 𝔾 C) (M : Y.Quotient)
include sym strong hom

end FormsAsCovers.Blur
