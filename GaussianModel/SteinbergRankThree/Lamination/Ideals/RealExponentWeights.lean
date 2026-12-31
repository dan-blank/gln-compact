import GaussianModel.SteinbergRankThree.Lamination.Diagonals.Boxes

noncomputable section

namespace SteinbergRankThree.Lam.Ideals

open Maass Half Function Filter Finset
open scoped NNReal

variable [Datum] {σ : Scale} {ι κ : Type} {h : ι → Gt} {a b c : ι} {ψ φ : Gt → ℝ} {S : Set Gt} {g : ι → G} {z : ι → Hs} {u v : Gt} {r s : ℝ≥0}

def translatedShift (h : ι → Gt) (a b : ι) (g : ι → G) (δ : Dˣ) : Gt := (h b)⁻¹ * shift (g a) (g b) δ * h a

def Near (h : ι → Gt) (g : ι → G) (z : ι → Hs) (a b : ι) (u : Gt) (r : ℝ≥0) : Prop :=
  r ≤ 1 ∧ ∃ δ, translatedShift h a b g δ = u ∧ gap (unitMat δ • z a) (z b) ≤ r

def near (h : ι → Gt) (a b : ι) (ψ : Gt → ℝ) (g : ι → G) (z : ι → Hs) : ℝ≥0 := ⨅ δ, gap (unitMat δ • z a) (z b) ^ ψ (translatedShift h a b g δ)

namespace Near

theorem symm (n : Near h g z a b u r) : Near h g z b a u⁻¹ r := by
  obtain ⟨o, δ, rfl, l⟩ := n
  refine ⟨o, δ⁻¹, by simp [translatedShift, shift, mul_assoc], ?_⟩
  rwa [← gap_smul (unitMat δ), map_inv, smul_inv_smul, gap_comm]

theorem trans (m : Near h g z a b u r) (n : Near h g z b c v s) : Near h g z a c (v * u) (r ⊔ s) := by
  obtain ⟨o, δ, rfl, k⟩ := m; obtain ⟨p, ε, rfl, l⟩ := n
  refine ⟨sup_le o p, ε * δ, by simp [translatedShift, shift, mul_assoc], (gap_triangle _ (unitMat ε • z b) _).trans (sup_le_sup ?_ l)⟩
  rwa [map_mul, mul_smul, gap_smul]

theorem mono (n : Near h g z a b u r) (l : r ≤ s) (o : s ≤ 1) : Near h g z a b u s := ⟨o, n.2.imp fun _ k => ⟨k.1, k.2.trans l⟩⟩

theorem le (n : Near h g z a b u r) {t : ℝ} (p : 0 ≤ t) (l : t ≤ ψ u) : near h a b ψ g z ≤ r ^ t := by
  obtain ⟨o, δ, rfl, k⟩ := n
  exact (ciInf_le' _ δ).trans ((NNReal.rpow_le_rpow k (p.trans l)).trans (Real.rpow_le_rpow_of_exponent_ge' r.2 o p l))

theorem self (δ) : Near h g z a b (translatedShift h a b g δ) (gap (unitMat δ • z a) (z b)) := ⟨gap_le_one .., δ, rfl, le_rfl⟩

end Near

theorem exists_single (s : Sparse graphSpread S) (h : ι → Gt) (a b g) (z : ι → Hs) :
    ∃ δ, ∀ ε ≠ δ, translatedShift h a b g ε ∉ S ∨ gap (unitMat ε • z a) (z b) = 1 := by
  have k := (s.translate (h b)⁻¹ (h a)).subsingleton (g a) (g b) (z a) (z b)
  by_contra! n
  obtain ⟨δ, -, x⟩ := n 1; obtain ⟨ε, n, y⟩ := n δ
  exact n (k y x)

theorem near_eq {δ} (k : ∀ ε ≠ δ, translatedShift h a b g ε ∉ S ∨ gap (unitMat ε • z a) (z b) = 1) (p : ∀ u, 0 ≤ ψ u) (l : ∀ u ∉ S, ψ u = 0) :
    near h a b ψ g z = gap (unitMat δ • z a) (z b) ^ ψ (translatedShift h a b g δ) := by
  refine (ciInf_le' _ δ).antisymm (le_ciInf fun ε => ?_)
  obtain rfl | n := eq_or_ne ε δ
  · rfl
  · refine (NNReal.rpow_le_one (gap_le_one ..) (p _)).trans ?_
    obtain k | k := k ε n <;> simp [k, l]

theorem exists_near (s : Sparse graphSpread S) (h : ι → Gt) (a b g z) :
    ∃ u r, Near h g z a b u r ∧ ∀ m : Gt → ℕ, (∀ u ∉ S, m u = 0) → near h a b (m ·) g z = r ^ m u :=
  let ⟨δ, k⟩ := exists_single s h a b g z
  ⟨_, _, .self δ, fun m l => by rw [near_eq k (by simp) (mod_cast l), NNReal.rpow_natCast]⟩

variable [Fintype ι] {x y : (ι → G) → (ι → Hs) → ℝ≥0} {m n : ℕ}

end SteinbergRankThree.Lam.Ideals
