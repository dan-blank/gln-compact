import GaussianModel.FormsAsCovers.GenericFibre.Band.Generic
import GaussianModel.FormsAsCovers.GenericFibre.RationalHeart.DenseFunctorLimits
import GaussianModel.FormsAsCovers.ShearedStability.GoodSheaves.AdditiveBounds

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.GenericFibreTheory.Bands
open CategoryTheory Limits Filter Topology RamanujanBound Rational FormsAsCovers.Sheaf.Fibre
open NullSerreQuotient (Q)
open scoped NNReal

variable {C C' K S : Type*} [Category C] [Abelian C] [SemiLength C] [Category C'] [Abelian C'] [SemiLength C'] [Category K] [Abelian K] [SemiLength K]
  {E : K ⥤ C} [E.Additive] [PreservesFiniteLimits E] [PreservesFiniteColimits E] [Scales E 1] {act : S → (E ⟶ E)} {w : ℕ → ℝ≥0} {μ θ : ℝ}

variable (K w) in
abbrev Family := BddFamily (hyperfilter ℕ) fun i => Scaled (w i) K

def seqNat (ν : ℕ → (E ⟶ E)) : terms E (hyperfilter ℕ) w ⟶ terms E (hyperfilter ℕ) w :=
  ⟨fun X => BddFamily.homMk fun i => (ν i).app (X.obj i), fun _ _ f => BddFamily.hom_ext fun i => (ν i).naturality (f.hom i)⟩

theorem tendsto_scaled {X Y : Family C w} (f : X ⟶ Y) :
    Tendsto (fun i => w i * rank ((ofScaled C (w i)).map (f.hom i))) (hyperfilter ℕ) (𝓝 (rank f)) := (BddFamily.tendsto_rank f).congr fun _ => rank_scaled ..

theorem Generic.limit (h : Generic act) {A : Family K w} {X Y : ℕ → Limit C (hyperfilter ℕ) w} (u : ∀ l, X l ⟶ (Q _).obj ((terms E _ w).obj A))
    (v : ∀ l, (Q _).obj ((terms E _ w).obj A) ⟶ Y l) (f : ℕ → ℕ → S) : ∃ g, ∀ l,
      rank (u l ≫ (Q _).map ((seqNat fun i => act (f l i)).app A) ≫ v l) ≤ 2 * rank (u l ≫ (Q _).map ((seqNat fun _ => act g).app A) ≫ v l) := by
  choose X' Y' u' v' e using fun l => exists_ends (u l) (v l)
  obtain ⟨g, k⟩ := h (ι := ℕ × ℕ) (A := fun k => A.obj k.2) (fun k => (ofScaled C _).map ((u' k.1).hom k.2))
    (fun k => (ofScaled C _).map ((v' k.1).hom k.2)) fun k => f k.1 k.2
  refine ⟨g, fun l => ?_⟩
  rw [e, e]
  exact le_of_tendsto_of_tendsto' (tendsto_scaled _) ((tendsto_scaled _).const_mul 2) fun i =>
    (mul_le_mul_of_nonneg_left (k (l, i)) (w i).2).trans_eq (mul_left_comm ..)

variable (T : C ⥤ C') [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T] [Scales T 1] (p : E ⋙ T ⟶ E ⋙ T)

variable {T p} (closed : Closed act) (hp : ∀ A, rank (p.app A) ≤ μ * len A) (hμ : μ ∈ Set.Icc 0 1)
include closed hp hμ

end FormsAsCovers.GenericFibreTheory.Bands
