import GaussianModel.FormsAsCovers.MainTheorem.Robustness.HodgeBound.ThetaVerticalPoles
import GaussianModel.FormsAsCovers.MainTheorem.Robustness.Hodge.ComparablePolarisationBound
import GaussianModel.FormsAsCovers.MainTheorem.Transport.SheafBounds

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Hodge
open CategoryTheory RamanujanBound RamanujanBound.Axes FormsAsCovers.Language Transport Filter Topology
open Grand.Limit (Divisors IsConvex)

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {a b K : ℝ}

section
variable {Y : X.Over} {H : (convex P).Convex} {h h' q : Deg H} {R : Type} [Ring R] [BigLength R] {t : (Y.all.axes H).Mod R → ℝ}

noncomputable def gaugeOf (h : Deg H) (θ : ℝ) (E : (Y.all.axes H).Mod R) : ℝ := thinOf h θ E + θ * size h E

theorem eventually_dominates (am : IsAmple (Y.all.rich H) h) (n : h' ∈ (Y.all.rich H).nef) : ∀ᶠ K : ℝ in atTop, Dom (Y.all.rich H) (K • h) h' := by
  obtain ⟨⟨k, l⟩, c, z, m⟩ := And.intro (Tests.Space.eventually_convex (-h')).exists am
  refine (eventually_ge_atTop (k / c)).mono fun K => .of_le am.nef (.of_nef n ?_)
  convert add_mem ((Y.all.rich H).nef.smul_mem (show 0 ≤ k / c by positivity) m) (show k • (Y.all.axes H).h + -h' ∈ (Y.all.rich H).nef from l) using 1
  rw [smul_sub, smul_smul, div_mul_cancel₀ _ z.ne']; module

end

variable {Y : ι → X.Over} {H : ι → (convex P).Convex} {R : ι → Type} [∀ i, Ring (R i)] [∀ i, BigLength (R i)] (l : Filter ι) (h : ∀ i, Deg (H i))

variable (Y) in
structure IsScale (Z : P → ℝ) : Prop where
  ample : ∀ᶠ i in l, IsAmple ((Y i).all.rich (H i)) (h i)
  grows : ∃ U, X.IsBig U ∧ ∀ N : ℝ, ∀ᶠ i in l, U + N • Z ≤ (h i).1

def HasDeepSizeBound (E : ∀ i, ((Y i).all.axes (H i)).Mod (R i)) : Prop := ∀ ε > 0, ∀ᶠ θ in 𝓝[>] 0, ∀ᶠ i in l, gaugeOf (h i) θ (E i) ≤ ε

def HasNorm (𝒞 : ∀ i, ((Y i).all.axes (H i)).Mod (R i) → Prop) (t : ∀ i, ((Y i).all.axes (H i)).Mod (R i) → ℝ) (a : ℝ) : Prop :=
  ∀ ⦃E⦄, HasDeepSizeBound l h E → (∀ᶠ i in l, 𝒞 i (E i)) → ∀ ε > 0, ∀ᶠ i in l, |t i (E i)| ≤ a * size (h i) (E i) + ε

def KilledByDivisor (𝒞 : ∀ i, ((Y i).all.axes (H i)).Mod (R i) → Prop) (D : P → ℝ) (i : ι) (E : ((Y i).all.axes (H i)).Mod (R i)) : Prop :=
  𝒞 i E ∧ ∃ W : Deg (H i), W.1 = D ∧ Grand.GradedComplexes.Kills (((Y i).all.cox (H i)).form W) (𝟙 E.obj)

variable {l h} {h' : ∀ i, Deg (H i)} {E F : ∀ i, ((Y i).all.axes (H i)).Mod (R i)} {𝒞 : ∀ i, ((Y i).all.axes (H i)).Mod (R i) → Prop} {t : ∀ i, ((Y i).all.axes (H i)).Mod (R i) → ℝ}

namespace HasDeepSizeBound
variable (deep : HasDeepSizeBound l h E)
include deep

theorem thin {ε} (z : 0 < ε) : ∀ᶠ θ in 𝓝[>] 0, ∀ᶠ i in l, thinOf (h i) θ (E i) ≤ ε :=
  ((deep ε z).and eventually_mem_nhdsWithin).mono fun _ k => k.1.mono fun _ => (le_add_of_nonneg_right (mul_nonneg k.2.le (size_nonneg ..))).trans

theorem under (nef : ∀ᶠ i in l, IsConvex (h i).1) (u : ∀ᶠ i in l, Under ((Y i).all.rich (H i)) (h i) K (F i) (E i)) : HasDeepSizeBound l h F := fun ε z => by
  obtain ⟨δ, y, lt⟩ := exists_pos_mul_lt z K
  filter_upwards [deep δ y, Ioc_mem_nhdsGT one_pos] with θ k m
  filter_upwards [k, u, nef] with i k u n
  exact (u.thin m.1.le m.2 (.refl (by exact Divisors.smul_mem m.1.le n)) _).trans ((mul_le_mul_of_nonneg_left k u.1).trans lt.le)

theorem change (z : 0 < K) (dom : ∀ᶠ i in l, IsConvex (h i).1 ∧ Dom ((Y i).all.rich (H i)) (K • h i) (h' i)) : HasDeepSizeBound l h' E := fun ε y => by
  have c₁ := cost_twist_constant_pos d 1; have c₂ := cost_twist_constant_pos d K
  obtain ⟨δ, y, lt⟩ := exists_pos_mul_lt y (cost d K * (1 + cost d 1 + K⁻¹))
  have lim : Tendsto (K * ·) (𝓝[>] 0) (𝓝[>] 0) := by simpa using Filter.TendstoNhdsWithinIoi.const_mul z (tendsto_id (x := 𝓝[>] 0))
  filter_upwards [lim.eventually ((deep δ y).and (Ioc_mem_nhdsGT one_half_pos)), eventually_mem_nhdsWithin] with θ ⟨k, m⟩ (pos : 0 < θ)
  filter_upwards [k, dom] with i k ⟨n, dom⟩
  have t : 0 ≤ thinOf (h i) (K * θ) (E i) := thin_nonneg ..
  have s := size_nonneg (h i) (E i)
  grw [gaugeOf, thinOf, thin_le (by exact n) dom, thin_le_thinOf (by exact n) (g := θ • h' i) (dom.smul pos.le).congr m.2, size_le (by exact n) dom, ← lt, ← k,
    gaugeOf, ← sub_nonneg]
  generalize thinOf (h i) (K * θ) (E i) = x at t
  field_simp; ring_nf; positivity

end HasDeepSizeBound

namespace HasNorm

theorem mono (k : HasNorm l h 𝒞 t a) (le : a ≤ b) : HasNorm l h 𝒞 t b := fun _ deep mem ε z =>
  (k deep mem ε z).mono fun _ x => x.trans (add_le_add_left (mul_le_mul_of_nonneg_right le (size_nonneg ..)) _)

theorem change (k : HasNorm l h' 𝒞 t a) (a0 : 0 ≤ a) (z : 0 < K) (dom : ∀ᶠ i in l, IsConvex (h i).1 ∧ Dom ((Y i).all.rich (H i)) (K • h i) (h' i)) :
    HasNorm l h 𝒞 t (a * cost d K) := fun E deep mem ε y =>
  ((k (deep.change z dom) mem ε y).and dom).mono fun i x => by grw [x.1, size_le (by exact x.2.1) x.2.2, mul_assoc]

end HasNorm
end FormsAsCovers.Summit.Robustness.Hodge
