import GaussianModel.FormsAsCovers.Boundary.UnitHalves.Defs
import GaussianModel.AllRanks.EntryTimes.Main

noncomputable section
namespace FormsAsCovers.Boundary
open Grand Grand.Entry Grand.Limit Grand.𝔸 Set Filter Topology
variable {n N M : ℕ} {P : Type} {c : Chain n} {w t τ s : ℝ}

theorem fibre_nonneg (c : Chain n) (N) : 0 ≤ fibre c N := add_nonneg c.z_nonneg (c.fibreWeight_nonneg N)

theorem fibre_le_of_dvd (c : Chain n) (d : N ∣ M) (h : M ≠ 0) : fibre c N ≤ fibre c M := by
  obtain ⟨k, rfl⟩ := d
  obtain ⟨a, b⟩ := mul_ne_zero_iff.1 h
  obtain s | p := z_cases c
  · have := c.anomaly_mul (k := N) (l := k) (mod_cast a) (mod_cast b)
    rw [← Nat.cast_mul, c.anomaly_nat h, c.anomaly_nat a, c.anomaly_nat b, s] at this
    unfold fibre; linarith [c.fibreWeight_nonneg k]
  · simp [fibre, atom_zp_eq_zero_of_z_pos p]

namespace Tiny
variable {c : P → Chain n} {u v : P → ℝ}

theorem exists_pos : Tiny c u → ∃ N ≠ 0, ∃ C > 0, ∀ p, |u p| ≤ C * fibre (c p) N
  | ⟨N, h, C, l⟩ => ⟨N, h, max C 1, by positivity, fun p => (l p).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (fibre_nonneg ..))⟩

protected theorem abs (h : Tiny c u) : Tiny c fun p => |u p| := by simpa only [Tiny, abs_abs] using h

theorem congr (h : Tiny c u) (e : ∀ p, u p = v p) : Tiny c v := funext e ▸ h

protected theorem zero : Tiny c fun _ => 0 := ⟨1, one_ne_zero, 0, by simp⟩

protected theorem add (h : Tiny c u) (k : Tiny c v) : Tiny c fun p => u p + v p := by
  obtain ⟨N, a, C, _, h⟩ := h.exists_pos
  obtain ⟨M, b, D, _, k⟩ := k.exists_pos
  have z := mul_ne_zero a b
  exact ⟨_, z, C + D, fun p => by
    grw [abs_add_le, h, k, add_mul, fibre_le_of_dvd _ (dvd_mul_right N M) z, fibre_le_of_dvd _ (dvd_mul_left M N) z]⟩

theorem mul : Tiny c u → ∀ r : ℝ, Tiny c fun p => r * u p
  | ⟨N, h, C, l⟩, r => ⟨N, h, |r| * C, fun p => by grw [abs_mul, l, mul_assoc]⟩

protected theorem neg (h : Tiny c u) : Tiny c fun p => -u p := by simpa using h.mul (-1)

protected theorem sub (h : Tiny c u) (k : Tiny c v) : Tiny c fun p => u p - v p := by simpa [sub_eq_add_neg] using h.add k.neg

protected theorem sum {ι : Type*} (s : Finset ι) {u : ι → P → ℝ} (h : ∀ i, Tiny c (u i)) : Tiny c fun p => ∑ i ∈ s, u i p := by
  induction s using Finset.cons_induction with
  | empty => simpa using Tiny.zero
  | cons i s _ ih => simpa using (h i).add ih

end Tiny

namespace Half

section Window
variable {N : Window} {A : Atoms c N} {φ : Test (Fin n) ℝ}

theorem exists_moderate (hw : 0 < w) (N : Window) : ∃ R : ℝ, 2 ≤ R ∧ N.size ≤ R ∧
    ∀ {c : Chain n} {A : Atoms c N} {t}, t < A.stop w → t ∈ c.times N.mod ∧ Moderate R (c.ball N t) := by
  obtain ⟨R, a, b, d, e⟩ := ((eventually_ge_atTop (2 : ℝ)).and <| (eventually_ge_atTop (N.size : ℝ)).and <|
    (eventually_ge_atTop w).and (eventually_ge_atTop (N.size / w))).exists
  refine ⟨R, a, b, fun {c A t} l => ?_⟩
  obtain ⟨i, s, m⟩ := (A.le_stop hw).1 le_rfl
  exact ⟨i l, m.moderate (i l) l (by grw [spread_mono c l.le, s, d]) b ((div_le_iff₀ hw).1 e)⟩

theorem abs_le_seminorm (φ : Test (Fin n) ℝ) (k : ℕ) (x : N.Point n) : |φ (N.point x)| ≤ φ.seminorm k * ((1 + ‖x.1‖) ^ k)⁻¹ :=
  (le_mul_inv_iff₀' (by positivity)).2 (φ.le_seminorm k (N.point x))

def sum (A : Atoms c N) (τ : ℝ) (φ : Test (Fin n) ℝ) : ℝ := φ 0 * τ + ∑' a, φ (N.point (A.addr a)) * A.age τ a

end Window

theorem reparam_sub_le_sub (M : ℕ) [NeZero M] (l : t ≤ τ) (m : τ ∈ c.times 1) : c.modulusChangeTime 1 M τ - c.modulusChangeTime 1 M t ≤ τ - t := by
  rw [Chain.modulusChangeTime, Chain.modulusChangeTime, c.time_sub M (c.atomic_radius m) ((c.strictMonoOn_radius 1).monotoneOn (c.isLowerSet_times 1 l m) m l)]
  conv_rhs => rw [← c.time_radius m, ← c.time_radius (c.isLowerSet_times 1 l m),
    c.time_sub 1 (c.atomic_radius m) ((c.strictMonoOn_radius 1).monotoneOn (c.isLowerSet_times 1 l m) m l)]
  obtain s | p := z_cases c
  · have := (c.beginsSharp s).ae_mem (c.atomic_radius m) (c.radius 1 t)
    rw [(c.beginsSharp s).measure_zeroAtom M (c.atomic_radius m) this, (c.beginsSharp s).measure_zeroAtom 1 (c.atomic_radius m) this]
    exact MeasureTheory.measureReal_mono (fun x h => ⟨h.1, lattice_le_of_dvd (one_dvd _) h.2⟩) (Chain.isCompact_box _ _).measure_lt_top.ne
  · have e (M) [NeZero M] := c.time_sub M (c.atomic_radius m) ((c.strictMonoOn_radius 1).monotoneOn (c.isLowerSet_times 1 l m) m l)
    rw [← e, ← e]
    change c.modulusChangeTime 1 M τ - c.modulusChangeTime 1 M t ≤ c.modulusChangeTime 1 1 τ - c.modulusChangeTime 1 1 t
    simp only [c.timeChange_eq_of_z_pos _ _ p, le_rfl]

end Half
end FormsAsCovers.Boundary
