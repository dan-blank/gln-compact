import GaussianModel.FormsAsCovers.ShtukaSquare.LongProducts.Toric

noncomputable section

namespace FormsAsCovers.Blur.Long
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass Grand.Count Filter Topology Finset
open Grand.Volume (Exact)
open Maass.Varieties.Volume (exists_root exists_chord tangent)
open Multiset (replicate replicate_succ cons_add add_cons)

variable {Ω : Lin} [Tensor Ω] {k : SubField Ω} {I : Type} {𝒰 : Ultrafilter I} {W X Y X' Y' G J M B : I → Sys Ω} {𝓑 : Submonoid (I → Sys Ω)} {d : ℕ} {μ μ' Λ Λ' : ℝ}

namespace Volumes

section
variable {hull : (I → Sys Ω) → ℝ → ℝ} (𝓥 : Volumes k 𝒰 hull W 𝓑 d)

theorem pow (x : X ∈ 𝓑) (a : ℕ) (L) : 𝓥.inter (X ^ a ::ₘ L) = a * 𝓥.inter (X ::ₘ L) := by
  induction a with
  | zero => simpa using 𝓥.mul (L := L) (one_mem _) (one_mem _)
  | succ a e => rw [pow_succ, 𝓥.mul (pow_mem x a) x, e]; push_cast; ring

theorem vol_nonneg (X) : 0 ≤ 𝓥.vol X := div_nonneg (𝓥.nonneg _) (by positivity)

structure InterNumberLe (X Y : I → Sys Ω) : Prop where
  left : X ∈ 𝓑
  right : Y ∈ 𝓑
  le (L) : 𝓥.inter (X ::ₘ L) ≤ 𝓥.inter (Y ::ₘ L)

variable {𝓥}

namespace InterNumberLe
theorem refl (x : X ∈ 𝓑) : 𝓥.InterNumberLe X X := ⟨x, x, fun _ => le_rfl⟩
theorem trans (h : 𝓥.InterNumberLe X Y) (h' : 𝓥.InterNumberLe Y X') : 𝓥.InterNumberLe X X' := ⟨h.1, h'.2, fun L => (h.3 L).trans (h'.3 L)⟩

theorem mul (h : 𝓥.InterNumberLe X Y) (h' : 𝓥.InterNumberLe X' Y') : 𝓥.InterNumberLe (X * X') (Y * Y') :=
  ⟨mul_mem h.1 h'.1, mul_mem h.2 h'.2, fun L => by rw [𝓥.mul h.1 h'.1, 𝓥.mul h.2 h'.2]; exact add_le_add (h.3 L) (h'.3 L)⟩

theorem inter (h : 𝓥.InterNumberLe X Y) (n L) : 𝓥.inter (replicate n X + L) ≤ 𝓥.inter (replicate n Y + L) := by
  induction n generalizing L with
  | zero => rfl
  | succ n e => grw [replicate_succ, cons_add, h.3, ← add_cons, e, replicate_succ, cons_add, add_cons]

theorem vol (h : 𝓥.InterNumberLe X Y) : 𝓥.vol X ≤ 𝓥.vol Y := div_le_div_of_nonneg_right (by simpa using h.inter d 0) (by positivity)

end InterNumberLe

end

variable [Complete Ω] [Products Ω] [Exact k] {𝓢 : Counting k 𝒰} (𝓥 : Volumes k 𝒰 𝓢.hull W 𝓑 d) (pos : 0 < d)
include pos

theorem hull_sub_le_add {η} (x : X ∈ 𝓑) (s : Systems k 𝒰 X) (l : 0 < Λ) (o : Λ < Λ') (full : Λ - η ≤ 𝓢.hull X Λ) :
    𝓢.hull X Λ' - 𝓢.hull X Λ ≤ Λ' / Λ * (𝓥.vol X - Λ + d * η) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero pos.ne'
  have le : 0 ≤ 𝓢.hull X Λ' - 𝓢.hull X Λ := sub_nonneg.2 (𝓢.meter.mono ⟨X, s⟩ l.le o.le)
  have z : 0 ≤ 𝓢.hull X Λ := 𝓢.meter.nonneg ⟨X, s⟩ l.le
  have z' := z.trans (sub_nonneg.1 le)
  obtain ⟨a, a0, rfl⟩ := exists_root d l
  obtain ⟨b, b0, rfl⟩ := exists_root d (l.trans o)
  have lt := lt_of_pow_lt_pow_left₀ _ b0.le o
  obtain ⟨c, e, c0, e0, u, sum, -, -, slope⟩ := exists_chord d a0.le lt
  replace sum : (c + e) * a ^ d = 1 := mul_left_cancel₀ a0.ne' (by linear_combination sum)
  have := 𝓥.bogomolov x u.1 u.2
  simp only [Fin.sum_univ_two, Matrix.cons_val] at this
  replace := (tangent d a0.le (by positivity)).trans this
  replace : (d + 1) * a ^ d * e * (𝓢.hull X (b ^ (d + 1)) - 𝓢.hull X (a ^ (d + 1))) ≤ 𝓥.vol X - a ^ (d + 1) + (d + 1) * η := by
    rw [vol]; linear_combination this + (d + 1) * full - (d + 1) * 𝓢.hull X (a ^ (d + 1)) * sum
  rw [div_mul_eq_mul_div, le_div_iff₀ l, Nat.cast_succ]
  generalize 𝓢.hull X (b ^ (d + 1)) - 𝓢.hull X (a ^ (d + 1)) = r at *
  linear_combination b ^ (d + 1) * this + r * a ^ d * b * slope + r * a ^ d * lt

end Volumes

theorem LongLe.of_le [Complete Ω] [Products Ω] [Exact k] {𝓢 : Counting k 𝒰} {X Y : Fam k 𝒰} (W : Fam k 𝒰) (h : 𝓢.meter.HullLe₂ X Y) : LongLe k 𝒰 𝓢.hull W X Y :=
  fun ε e => .of_forall fun m M s _ l => ((h.pow m).trans (.of_dvd (dvd_mul_right _ (W ^ ⌈ε * m⌉₊)))).cov e.le ⟨M, s⟩ l

end FormsAsCovers.Blur.Long
