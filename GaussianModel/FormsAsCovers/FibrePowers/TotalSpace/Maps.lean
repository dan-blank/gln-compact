import GaussianModel.FormsAsCovers.FibrePowers.TotalSpace.Fraction
import GaussianModel.FormsAsCovers.FibrePowers.TotalSpace.Independence

noncomputable section
namespace FormsAsCovers.Powers
open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Set Function Filter Topology MulOpposite
open Submodule (span subset_span span_le)
open scoped Pointwise

variable {K F F' F₀ F₁ E E' : Type} [OpField K] [OpField F] [OpField F'] [OpField F₀] [OpField F₁] [Consts K F] [AddCommGroup E] [Module ℚ E] [AddCommGroup E'] [Module ℚ E']
  {Λ δ : ℝ}

theorem IsFree.map [Module.Finite ℚ E] {x : AddChar E F} (h : IsFree K x) (comm : ∀ k s, Commute (x k) s) (i : F →ₒ F') : @IsFree K F' E _ _ ⟨i.comp (emb K F)⟩ (i <| x ·) := by
  let _ : Consts K F' := ⟨i.comp (emb K F)⟩
  obtain ⟨v, inj⟩ := exists_order E
  refine Leads.isFree (fun k b z m => ?_) inj
  obtain ⟨S, low, u, rfl⟩ := (Submodule.mem_span_image_iff_exists_fun _).1 m
  refine (h.leads comm v k b _ (sum_mem (t := .univ) fun (l : S) _ => Submodule.smul_mem _ (u l) (subset_span ⟨l, low l.2, rfl⟩))).trans_eq ?_
  rw [← i.rank_map]; simp only [smul_eq, map_add, map_mul, map_sum]; rfl

variable {X : Pads K E} {Q : Val E → ℝ}

omit [Module ℚ E'] [Consts K F] in
theorem IsNarrow.image [Consts F₀ F] [Consts F₁ X.F] {x : AddChar E' F} {N : Set F} {t} {g : 𝔖} {f : E' → E} {σ : F₀ → F₁} (h : IsNarrow X Q δ (term X.x '' (Prod.map f σ '' t)))
    (i : F →ₒ X.F) (units : ∀ φ, i (x φ) = X.x (f φ)) (old : ∀ s, i (emb F₀ F s) = emb F₁ X.F (σ s)) (sub : (g • ·) '' N ⊆ term x '' t) : IsNarrow X Q δ (i '' N) :=
  Eventually.mono h fun n => le_trans <| (excess_tens_copy g ..).ge.trans <| excess_mono le_rfl (tens_mono (by
    rintro _ ⟨_, ⟨s, m, rfl⟩, rfl⟩
    obtain ⟨p, m, e⟩ := sub ⟨s, m, rfl⟩
    exact ⟨_, ⟨p, m, rfl⟩, by simpa [term, units, old] using congrArg i e⟩) subset_rfl) subset_rfl

theorem tendsto_of_isNarrow {N : ℕ → Set X.F} (f : ∀ i, (N i).Finite) (h : ∀ t > (0 : ℚ), ∀ δ > 0, ∀ᶠ i in late, IsNarrow X ((t : ℝ) • X.H) δ (N i)) :
    Tendsto N late (X.sections 0) := fun U u => by
  obtain ⟨n, z, ε, p, mem⟩ := ((eventually_gt_atTop 0).and (tendsto_inv_nat.eventually (X.eventually_basis u))).exists
  obtain ⟨δ, d, lt⟩ := exists_pos_mul_lt p (max 1 (X.vol ((n : ℝ)⁻¹ • X.H)))
  refine (h (n : ℚ)⁻¹ (by positivity) δ d).mono fun i h => mem _ (f i) (Eventually.mono h fun j h => ?_)
  refine (excess_le_mul (K := K) (le_max_left ..)).trans (lt.le.trans' (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  grw [← le_max_right]; simpa [two_mul, add_smul] using h

theorem tendsto_image_pad {K' : Type} [OpField K'] {B : Pads K' E'} (i : B.F →ₒ X.F) {g : E' →+ E} (units : ∀ φ, i (B.x φ) = X.x (g φ))
    (h : Tendsto (i '' B.base ·) late (X.sections 0)) (D) : Tendsto (i '' B.pad D ·) late (X.sections fun G => D (G.comp g)) := by
  simpa only [Pads.pad, image_mul, image_image, units] using
    tendsto_monomials (D := fun G => D (G.comp g)) h (fun n => (B.finite_grid n D).image g) fun _ => forall_mem_image.2 fun _ m G => m.2 (G.comp g)

end FormsAsCovers.Powers
