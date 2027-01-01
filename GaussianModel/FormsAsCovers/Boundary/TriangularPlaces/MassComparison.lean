import GaussianModel.FormsAsCovers.Boundary.TriangularPlaces.Defs
import GaussianModel.AllRanks.EntryTimes.AdelicBumps

noncomputable section
namespace FormsAsCovers.Boundary.Bars
open Grand Grand.𝔸 Grand.Chain Grand.Chain.Blocks MeasureTheory Set Filter Topology
variable {n N : ℕ} {U K : Set (Fin n → 𝔸)} {θ φ : Test (Fin n) ℝ} {μ ν : Measure (Fin n → 𝔸)} {u : Fin n → 𝔸} {a b : ℝ} {r r' : ℚ}

structure IsPositiveDefiniteBump (U : Set (Fin n → 𝔸)) (θ : Test (Fin n) ℝ) : Prop where
  nonneg (x) : 0 ≤ θ x
  le_one (x) : θ x ≤ 1
  even (x) : θ (-x) = θ x
  zero : θ 0 = 1
  mem {x} : θ x ≠ 0 → x ∈ U
  definite (x) : 0 ≤ Test.mirror θ x
  compact : HasCompactSupport θ

theorem exists_isPositiveDefiniteBump (o : U ∈ 𝓝 0) : ∃ θ, IsPositiveDefiniteBump U θ := by
  obtain ⟨R, p, N, z, s⟩ := exists_box_subset o
  have := NeZero.mk z
  have h := Entry.isBump_round (E := Euc (Fin n)) p
  have l := h.lives N 0
  have m {x} (z : Entry.bump (Entry.round (Euc (Fin n)) R) N 0 x ≠ 0) : x ∈ box R N := ⟨by simpa using l.near z, by simpa using l.mem z⟩
  refine ⟨_, h.bump_nonneg (M := N) 0, fun x => le_of_abs_le (l.abs_le x), fun x => by rw [← Entry.bump_neg h.even, neg_zero],
    Entry.bump_self.trans h.zero, fun z => s (m z), fun x => ?_, .intro (isCompact_box R N) fun _ => not_imp_comm.1 m⟩
  rw [Entry.mirror_cell h.even]
  exact mul_nonneg (by positivity) (by split_ifs; exacts [h.definite _, le_rfl])

variable (n) in
def standardBump : Test (Fin n) ℝ := (exists_isPositiveDefiniteBump (box_mem_nhds (ι := Fin n) one_pos one_ne_zero)).choose

theorem isPositiveDefiniteBump_box_one : IsPositiveDefiniteBump (box 1 1) (standardBump n) := (exists_isPositiveDefiniteBump (box_mem_nhds one_pos one_ne_zero)).choose_spec

def bumpMass (c : Chain n) (s : ℝ) : ℝ := c.upto s (standardBump n)

variable (c : Chain n)

theorem bumpMass_sub (l : a ≤ b) : bumpMass c b - bumpMass c a = ∫ x, standardBump n x ∂c.fwd.green a b := c.upto_sub l _

theorem integral_green_pos (l : a < b) (p : ∀ x, 0 ≤ φ x) (z : φ 0 ≠ 0) : 0 < ∫ x, φ x ∂c.fwd.green a b :=
  (integral_pos_iff_support_of_nonneg p (c.fwd.integrable φ a b)).2 (c.fwd.pos l (φ.continuous.isOpen_support.mem_nhds z)).bot_lt

theorem strictMono_reparam : StrictMono (bumpMass c) := fun _ _ l =>
  sub_pos.1 (bumpMass_sub c l.le ▸ integral_green_pos c l isPositiveDefiniteBump_box_one.nonneg (by simp [isPositiveDefiniteBump_box_one.zero]))

@[gcongr] theorem bumpMass_mono (l : a ≤ b) : bumpMass c a ≤ bumpMass c b := (strictMono_reparam c).monotone l

theorem reparam_mirror_neg (s) : bumpMass c.mirror (-s) = c.G (Test.mirror (standardBump n)) - c.upto s (Test.mirror (standardBump n)) := by
  rw [← c.mirror_G, ← c.mirror.upto_add_mirror (-s), neg_neg]; exact (add_sub_cancel_right ..).symm

@[simp] theorem scale_one (s) : c.fwd.scale 1 s = s := (c.fwd.scale 1).injective (by rw [← c.fwd.scale_mul one_ne_zero one_ne_zero, mul_one])

theorem scale_inv (z : r ≠ 0) (s) : c.fwd.scale r (c.fwd.scale r⁻¹ s) = s := by rw [← c.fwd.scale_mul z (inv_ne_zero z), mul_inv_cancel₀ z, scale_one]

theorem scale_mirror (z : r ≠ 0) (s) : c.mirror.fwd.scale r (-s) = -c.fwd.scale r⁻¹ s := by
  apply (strictMono_reparam c.mirror).injective
  have h := c.mirror.upto_add_mirror (-s) (shrink r (standardBump n))
  rw [neg_neg, mirror_mirror, mirror_shrink z, upto_shrink _ z, upto_shrink _ (inv_ne_zero z), G_shrink _ z, anomaly_inv, mirror_mirror,
    Test.mirror_apply_zero, mirror_G] at h
  rw [reparam_mirror_neg, bumpMass]; linarith

end FormsAsCovers.Boundary.Bars
