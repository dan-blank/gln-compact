import GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.Cone.SubspaceFiltration
import GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.Cone.ApproximatelyExactProduct
import GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Thickening.FixedAction
import GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Sheaves.GeneratedLattice

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Far.Double

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Diagonal Diagonal.Seeds
open Diagonal.LatticeTranslates (spanned_keeps)
open scoped ENNReal NNReal

local notation "𝔤" => Grand.ParametrisedFamilies.gauge _

variable {P I : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {h : (Summit.convex P).Convex} {θ δ : ℝ} {m : ℝ≥0} {D : P → ℝ}

variable [NeZero d] {A : Native X} (L : A.Limit) {U V : A.Sub}

theorem lim_square (keeps : ∀ ⦃Z⦄, A.Full Z → 𝔤 Z ⊥ ≠ ∞ → 𝔤 Z ⊥ ≤ 𝔤 (L.lim Z) ⊥) {π : Module.End A.R A.N} {π' : Module.End L.R L.N}
    (comm : ∀ (c : X.self.C) v, π (A.y (emb _ _ c) v) = A.y (emb _ _ c) (π v)) (lift : ∀ Z, (L.lim Z).map π' = L.lim (Z.map π))
    (u : A.Full U) (v : A.Full V) (a : 𝔤 U ⊥ ≠ ∞) (b : 𝔤 V ⊥ ≠ ∞) :
    L.lim (U ⊓ V.comap π) ≤ L.lim U ⊓ (L.lim V).comap π' ∧ 𝔤 (L.lim U ⊓ (L.lim V).comap π') (L.lim (U ⊓ V.comap π)) = 0 := by
  have le : L.lim (U ⊓ V.comap π) ≤ L.lim U ⊓ (L.lim V).comap π' :=
    le_inf (L.mono inf_le_left) (Submodule.map_le_iff_le_comap.1 ((lift _).trans_le (L.mono (Submodule.map_le_iff_le_comap.2 inf_le_right))))
  obtain ⟨x, y⟩ := ENNReal.add_ne_top.1 ((Wide.gauge_square 𝔤 π U V).trans_ne (ENNReal.add_ne_top.2 ⟨a, b⟩))
  have p := keeps (Wide.full_inf u (V := V.comap π) fun c w m => by simpa only [Submodule.mem_comap, comm] using v c m) x
  have q := keeps (Wide.full_join (U := U.map π) (fun c => Submodule.map_le_iff_le_comap.2 fun w m => ⟨_, u c m, comm c w⟩) v) y
  refine ⟨le, nonpos_iff_eq_zero.1 (Wide.gauge_le_of_le _ le (ne_top_of_le_ne_top x (L.gauge_bot _)) (ENNReal.le_of_add_le_add_right (ne_top_of_le_ne_top y (L.gauge_bot _)) ?_))⟩
  calc _ = 𝔤 (L.lim U) ⊥ + 𝔤 (L.lim V) ⊥ := by rw [L.sup, ← lift, Wide.gauge_square]
    _ ≤ 𝔤 U ⊥ + 𝔤 V ⊥ := add_le_add (L.gauge_bot _) (L.gauge_bot _)
    _ ≤ _ := by rw [← Wide.gauge_square 𝔤 π, add_zero]; exact add_le_add p q

variable {B : Diagonal.Base X} {wide : ℕ → Set (UltraPower X.F tripleUltrafilter)} {β : Set (X.self.Fn →ₒ X.self.Fn)} {F₀ : Subring X.F} {κ : Diagonal.Kernel B wide β F₀} {t : ℝ}

variable (f : Subquotient₃.ScaledKernel κ t) {𝔅 : (P → ℝ) → Set X.self.Fn} (spans : B.Spans 𝔅 wide) {l : Filter I} {E : I → B.cone} (deep : Tendsto E l B.deep)
  {h : I → (Summit.convex P).Convex} (under : ∀ᶠ i in l, (E i).1 ≤ (h i).1) {A : I → Native X} (L : ∀ i, (A i).Limit) {V : ∀ i, (A i).Sub} {a : ∀ i, Deg (h i)} (pos : 0 < θ)
  (above : ∀ᶠ i in l, IsConvex ((a i).1 - θ • (h i).1)) (size : ∀ᶠ i in l, (Grand.ParametrisedFamilies.gauge _) ((L i).hull (V i) (a i)) ⊥ ≤ m)

include spans deep under pos above size

end FormsAsCovers.Summit.Far.Double
