import GaussianModel.FormsAsCovers.NearClass.RealPlaces.CuspWeights
import GaussianModel.FormsAsCovers.NearClass.RealPlaces.Thom

namespace FormsAsCovers.Near.Copy
open Grand Filter Topology NumberField Infinity Arch
open Grand.Limit hiding Tame
open FormsAsCovers.Graph (Pair IsDivisor IsGauss)
open FormsAsCovers.Tests.Flat (IsUnits std)
open FormsAsCovers.Tests.Global (frames mark span)
open FormsAsCovers.Tests.Cusp (IsTame weight)
open scoped ContDiff Classical

variable {n j N d : ℕ} {P : Type} [Divisors P] [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] {pr : P → Pair n} {W D : P → ℝ} {ε δ : ℝ}
  {t l : Fin (frank n) → Fin n → ℤ}

variable (N) in
theorem exists_cusp_parts [NeZero N] (pδ : 0 < δ) (pε : 0 < ε) : ∃ η > 0,
    ∀ {ι : GL (Fin (frank n)) ℂ ≃ₜ* GL (Fin (frank n)) (mixedEmbedding.mixedSpace (Fld n))} {v}, (∀ g i j, (ι g i j).2 v = g i j) → ∀ {φ χ},
    IsTame N φ → (∀ D ∈ Capelli.envelope (frank n), ∃ ψ, Capelli.Takes ι D φ ψ ∧ Grand.Cusp.Decays ψ) → ContDiff ℝ ∞ χ → (∀ σ, χ σ ≠ 0 → |σ| < η) →
      ∃ f : Parts n δ, (∀ i y, f.w i y ≠ 0 → n * dist y std ≤ min δ ε) ∧
        ∀ x ∈ frames n, HasSum (fun i => f.c i * push (mark N (f.h i).1) (f.w i) (span N x)) (weight N φ χ (span N x)) :=
  (exists_parts n N (lt_min pδ pε)).imp fun _ => .imp_right fun parts _ _ e _ _ tame decays smooth narrow =>
    let ⟨f, sum⟩ := parts _ (isRapid_weight e tame decays smooth (.of_support_subset_isCompact isCompact_Icc fun σ m => abs_le.1 (narrow σ m).le))
      fun _ ne => narrow _ (Tests.Cusp.support_weight ne)
    ⟨{ f with support := fun i y ne => (le_min_iff.1 (f.support i y ne)).1 }, f.support, sum⟩

end FormsAsCovers.Near.Copy
