import GaussianModel.SteinbergRankThree.Picard.Modules.IntersectionNumbers.TwoRootBound.RootRelations
import GaussianModel.SteinbergRankThree.Picard.Modules.IntersectionNumbers.Statement

namespace SteinbergRankThree.Picard.Modules.Lower

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hodge Family Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} (v : S.Var)

structure Fibre (T T' : Frame Ω G P) (β ψ : Profile G) (r : Root Ω G P) (F : Set Site) where
  J : Ω.Sub Unit
  le : T.K v.pt β ⊔ T.D T' ψ ⊔ r.rootRelations T' β ≤ J
  field : v.field J
  off : On Fᶜ J

instance {T T' β ψ r F} : Nonempty (Fibre v T T' β ψ r F) := ⟨⊤, le_top, Class.top _, Class.top _⟩

variable [v.Pointed]

structure Good (β : Profile G) (V : Set G) (ψ : Profile G) : Prop where
  ne_zero : ψ ≠ 0
  const {u T T'} : 0 < u → Sized v u 2 T → Sized v u 2 T' → Disjoint T.sites T'.sites → v.const (T.D T' (u • ψ))
  out {ε : ℝ} : 0 < ε → ∃ δ > 0, ∀ᶠ γ in thin G, ∀ u ≥ 1, ∀ {r : Root Ω G P} {X T T' F}, r.Thick v X u γ δ → r.frame.width = u → v.const r.null →
    On r.sites r.null → Sized v u 2 T → Sized v u 2 T' → Four T T' F r.sites → ∀ᶠ q in v.variety.pads u, ∃ f : Fibre v T T' (u • β) (u • ψ) r F,
      (1 - ε) * (β.area ^ 2 * ψ.area) * (T.unit * u ^ 2 * (T'.unit * u ^ 2) * r.unit) ≤ exc (T.space ⊓ T'.space ⊓ r.source) f.J ∧
      ∀ M : Sys Ω, M.Over v.const v.field → ∀ c ≥ 0, (∀ h ∈ V, (1 - δ) * c ≤ (M * moved v h X).hull v.const c) →
        (1 - ε) * c ≤ (M * (q.1 * q.1) * sys (T.space ⊓ T'.space ⊓ r.source) f.J).hull v.const c

variable {v} {𝓕 : Family v.variety} {X Y : ℕ → Sys Ω} {K : Set G} {c δ : ℝ}

end SteinbergRankThree.Picard.Modules.Lower
