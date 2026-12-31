import GaussianModel.FormsAsCovers.Sheaf.SequenceRing.Tower
import GaussianModel.FormsAsCovers.Sheaf.SequenceRing.ApproximateGraph
import GaussianModel.FormsAsCovers.Sheaf.Roof.Defs

noncomputable section

namespace FormsAsCovers.Sheaf

open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Function Filter Topology FormsAsCovers.Sheaf.Ring
open Grand.Toric (seg)

namespace Tower

variable {I G β : Type} [AddCommGroup G] [Module ℚ G] [Fintype β] (T : Tower I G) {J : ℕ}

structure Base where
  B (i) : Subalgebra ℚ (T.Y i).Lim
  const (i) (c : UltraPower T.K late) : emb _ _ c ∈ B i
  unit (i) (q : ℚ) : (T.Y i).unit (q • T.φ i) ∈ B i
  H : G
  nonneg (i) : 0 ≤ T.deg i H
  le (i) : T.deg i H ≤ T.deg i T.H

abbrev whole : T.Base := ⟨fun _ => ⊤, by simp, by simp, T.H, T.H_nonneg, fun _ => le_rfl⟩

variable {T} (𝔹 : T.Base) (s : β → T.Seq)

def Base.Matches : Prop := ∃ᶠ n in atTop, ∀ Z, ∀ ε > 0, ∃ R, ∀ᶠ J : ℕ in atTop, ∀ᶠ i in T.𝒰,
  Nonempty (Matched (𝔹.B i) (T.deg i (T.h J)) (T.deg i (𝔹.H + (J : ℚ)⁻¹ • T.f)) ((J : ℚ)⁻¹ • T.φ i) (s · i) n (n * J) R Z ε)

structure Base.Columns (n R J : ℕ) (η : ℚ) where
  Λ : Bool → T.Seq
  separate : Separate R Λ
  mem (i b) : Λ b i ∈ (T.Y i).𝒜 0 ∧ Λ b i ∈ 𝔹.B i ∧ ∀ k, Commute (Λ b i) (s k i)
  𝒳 : AddSubgroup (Bool → T.Seq)
  spans {ι : Type} [Fintype ι] {m : ℕ} {w b : G} (c : Bool → ι → T.Seq) : m ≤ J → (∀ i, T.deg i w ≤ (n : ℝ) • T.deg i (T.h J)) → (∀ t l, c t l ∈ T.filt (b - w)) →
    (∀ l, ∃ g ∈ 𝒳, ∃ k, ∃ j ≤ m, ∀ t, c t l = Λ t ^ (m - j) * T.ξ J ^ j * (s k * g t)) → T.rank c (fun _ => w) ≤ T.vol b + η
  onto {a w : G} {q : ℚ} : 0 < q → T.Nef a → T.Nef w → (∀ i, T.deg i a ≤ (n : ℝ) • T.deg i (T.H + T.f)) →
    (∀ i, T.deg i (q • T.h J + w) ≤ (n : ℝ) • T.deg i (T.h J)) → (∀ i, ∀ φ ∈ Toric.points (T.deg i a), (T.Y i).unit φ ∈ 𝔹.B i) → ∀ t,
    ∃ (N : ℕ) (g : Fin N → Bool → T.Seq), (∀ l, g l ∈ 𝒳 ∧ ∀ t, g l t ∈ T.filt (a + η • (𝔹.H + T.f)) ∧ ∀ i, g l t i ∈ 𝔹.B i) ∧
      T.vol (a + w) ≤ T.rank (fun (_ : Unit) l => g l t) (fun _ => q • T.h J + w) + η

variable {𝔹 s}

end Tower

end FormsAsCovers.Sheaf
