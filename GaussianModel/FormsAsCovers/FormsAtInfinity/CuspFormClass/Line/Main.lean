import GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Line.CuspFormClass
import GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Line.Tower

namespace FormsAsCovers.Infinity.True

open Filter Topology NumberField Near.Arch
open FormsAsCovers.Graph (Pair IsChains IsDivisor IsGauss Meets)
open GaussianFoundations.Laurent (OpField)
open Grand (HasField Fld frank fdeg PolyFun)
open Grand.Limit (Divisors IsConvex units)
open Near.Copy (whole isWhole)
open Near.Line (pt stages)
open Tests (Stage)
open Tests.Space (under)
open Tests.Cusp (weight)
open scoped Classical

noncomputable section

variable {n N d : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] {X P : Type} [Divisors X] {pr : X → Pair n} {υ : X → ℝ}

theorem IsFamily.line (h : IsFamily pr) : IsFamily fun x : X × ℝ => pr x.1 := by
  have up {m} [HasField m] {c : X → Grand.Chain m} (k : IsChains c) : IsChains fun x : X × ℝ => c x.1 := by
    obtain ⟨j, C, l⟩ := k.3
    refine ⟨(k.1 ·.1), fun f => Submodule.mem_sup_left ⟨_, k.2 f, rfl⟩, j, |C|, fun f x => (l f x.1).trans ?_⟩
    have := Grand.Limit.majorant_pos x.1; have : 0 ≤ f.gauge j := Grand.Test.gauge_nonneg ..
    gcongr
    exacts [le_abs_self C, le_add_of_nonneg_right (abs_nonneg _)]
  exact ⟨up h.1, up h.2, h.3.imp fun _ k => ⟨k.1, (k.2 ·.1)⟩⟩

theorem unit_snd : Prod.snd ∈ units (X × ℝ) := Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)

variable [NeZero n] [IsGauss (Fld n)]

variable {i : 𝓞 (Fld n)} (hi : i * i = -1) (two : fdeg n = 2) (rank : 2 ≤ frank n)
  {ι : GL (Fin (frank n)) ℂ ≃ₜ* GL (Fin (frank n)) (mixedEmbedding.mixedSpace (Fld n))} {w : {w : InfinitePlace (Fld n) // w.IsComplex}} (e : ∀ g a b, (ι g a b).2 w = g a b)
include hi two rank e

end

end FormsAsCovers.Infinity.True
