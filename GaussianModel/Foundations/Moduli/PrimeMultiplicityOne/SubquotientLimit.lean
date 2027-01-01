import GaussianModel.Foundations.Galois.Roots.Specialisation

noncomputable section
namespace GaussianFoundations.Moduli.Once
open Lin.Sub Filter Topology Galois Equiv
variable {F N : Lin} {ι κ : Type} [Finite ι] [Finite κ]

section
variable [Ranked F] {β : ℕ → Type} [∀ k, Finite (β k)] {X Y Z : ∀ k, F.Sub (β k)}

variable (X Y) in
def Nearly : Prop := Tendsto (fun k => exc (X k) (Y k)) atTop (𝓝 0)

namespace Nearly

theorem of_le (h : ∀ᶠ k in atTop, X k ≤ Y k) : Nearly X Y := tendsto_const_nhds.congr' (h.mono fun _ h => (excess_eq_zero₂.2 h).symm)

theorem trans (h : Nearly X Y) (h' : Nearly Y Z) : Nearly X Z := squeeze_zero (by simp) (fun k => excess_triangle₄ _ (Y k) _) (by simpa using h.add h')

theorem mono {X' Y' : ∀ k, F.Sub (β k)} (h : Nearly X Y) (l : ∀ k, X' k ≤ X k) (l' : ∀ k, Y k ≤ Y' k) : Nearly X' Y' :=
  squeeze_zero (by simp) (fun k => excess_mono₃ (l k) (l' k)) h

theorem le (h : Nearly X Y) {ε : ℝ} (p : 0 < ε) : ∀ᶠ k in atTop, exc (X k) (Y k) ≤ ε := h.eventually_le_const p

end Nearly
end

open scoped Classical
variable [Tensor F] {R S : Set Site} {e : Site ≃ {s // s ∉ R}} {K M : ∀ k : ℕ, F.Sub (Fin k)}

variable (N e K M) in
structure Space [Sited N] where
  lim {ι : Type} [Finite ι] : (∀ k, F.Sub (Fin k × ι)) → N.Sub ι
  lim_perm {ι : Type} [Finite ι] (g : Perm Site) (X : ∀ k, F.Sub (Fin k × ι)) : lim (fun k => perm (g.extendDomain e) (X k)) = perm g (lim X)
  le_comap {ι κ : Type} [Finite ι] [Finite κ] {f : Mat ι κ} {X Y} : (∀ k, X k ≤ comap (f.right _) (Y k)) → lim X ≤ (lim Y).comap f
  le {ι : Type} [Finite ι] {X Y} : Nearly (fun k => X k ⊓ (M k).left ι) (fun k => Y k ⊔ (K k).left ι) → lim X ≤ lim Y
  inf {ι : Type} [Finite ι] (X Y) : lim X ⊓ lim Y = lim fun k => (X k ⊔ (K k).left ι) ⊓ (Y k ⊔ (K k).left ι)
  sup {ι : Type} [Finite ι] (X Y) : lim X ⊔ lim Y = lim fun k => X k ⊓ (M k).left ι ⊔ Y k
  rk_eq {ι : Type} [Finite ι] {X} {b : ℝ} :
    Tendsto (fun k => rk (X k ⊓ (M k).left ι) - rk (X k ⊓ (K k).left ι) - b * (rk (M k) - rk (K k))) atTop (𝓝 0) → rk (lim X) = b

namespace Space
variable [Sited N] (V : Space N e K M)

theorem mono {X Y : ∀ k, F.Sub (Fin k × ι)} (l : ∀ k, X k ⊓ (M k).left ι ≤ Y k) : V.lim X ≤ V.lim Y :=
  V.le (.of_le (.of_forall fun k => le_sup_of_le_left (l k)))

variable (hK : ∀ k, On R (K k)) (hM : ∀ k, On R (M k))
include hK hM

end Space
end GaussianFoundations.Moduli.Once
