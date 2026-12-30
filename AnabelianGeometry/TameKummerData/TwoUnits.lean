import Mathlib

namespace TameKummerData

structure S2Base (p : ℕ) (M : Type) [NormedField M] where
  pi : M
  norm_pi_pos : 0 < ‖pi‖
  norm_pi_lt_one : ‖pi‖ < 1
  discrete : ∀ x : M, x ≠ 0 → ∃ k : ℤ, ‖x‖ = ‖pi‖ ^ k
  eAbs : ℕ
  eAbs_pos : 0 < eAbs
  norm_p : ‖((p : ℕ) : M)‖ = ‖pi‖ ^ eAbs
  teich : Submonoid M
  teich_norm : ∀ z ∈ teich, ‖z‖ = 1
  teich_rep : ∀ x : M, ‖x‖ = 1 → ∃! z : M, z ∈ teich ∧ ‖x - z‖ < 1
  frob : M ≃+* M
  frob_norm : ∀ x : M, ‖frob x‖ = ‖x‖
  frob_teich : ∀ z ∈ teich, frob z = z ^ p

structure S2Tower (p : ℕ) (M : Type) [NormedField M] (B : S2Base p M) (L : ℕ → Type)
    [∀ m, NormedField (L m)] [∀ m, NormedAlgebra M (L m)] where
  e : ℕ → ℕ
  e_pos : ∀ m, 0 < e m
  e_coprime : ∀ m, Nat.Coprime (e m) p
  varpi : ∀ m, L m
  varpi_pow : ∀ m, varpi m ^ e m = algebraMap M (L m) B.pi
  basis : ∀ m (x : L m), ∃! c : Fin (e m) → M,
    x = ∑ r : Fin (e m), algebraMap M (L m) (c r) * varpi m ^ (r : ℕ)

structure S2Class (p : ℕ) [Fact p.Prime] (M : Type) [NormedField M] where
  u : M
  u_principal : ‖u - 1‖ < 1
  ex : ℤ_[p]

def S2Class.Same {p : ℕ} [Fact p.Prime] {M : Type} [NormedField M] (a b : S2Class p M) : Prop :=
  a.u = b.u ∧ a.ex = b.ex

def RepresentsClassModTeichmuller {p : ℕ} [Fact p.Prime] {M : Type} [NormedField M] (B : S2Base p M)
    (a : S2Class p M) (x : M) : Prop :=
  ∃ z ∈ B.teich, ∃ k : ℤ, x = z * a.u * B.pi ^ k ∧ (k : ℤ_[p]) = a.ex

end TameKummerData
