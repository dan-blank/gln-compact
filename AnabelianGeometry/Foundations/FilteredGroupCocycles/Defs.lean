import Mathlib

universe u v' w'

namespace PadicSections

abbrev W (p : ℕ) := ZMod p × ZMod p

structure LinData (p : ℕ) (L : Type u) [AddCommGroup L] [Module (ZMod p) L] where
  pr : ℕ → L →ₗ[ZMod p] L
  Lie : Submodule (ZMod p) L
  ι : W p →ₗ[ZMod p] L
  ad : W p →ₗ[ZMod p] L →ₗ[ZMod p] L
  projProj : ∀ m n f, pr m (pr n f) = if m = n then pr n f else 0
  ext : ∀ n f, (∀ i, n < i → pr i f = 0) → f = ∑ i ∈ Finset.range (n + 1), pr i f
  bdd : ∀ f, ∃ n, ∀ i, n < i → pr i f = 0
  proj_mem₂ : ∀ n, ∀ f ∈ Lie, pr n f ∈ Lie
  projZeroOfMemLie : ∀ f ∈ Lie, pr 0 f = 0
  ι_mem : ∀ x, ι x ∈ Lie
  ι_inj : Function.Injective ι
  ι_deg : ∀ x, pr 1 (ι x) = ι x
  ad_zero : ∀ x f, pr 0 (ad x f) = 0
  ad_deg : ∀ x n f, pr (n + 1) (ad x f) = ad x (pr n f)
  A0 : ∀ x, ad x (ι x) = 0
  A1 : ∀ x, x ≠ 0 → ∀ f ∈ Lie, ad x (pr 1 f) = 0 → ∃ t : ZMod p, pr 1 f = t • ι x
  A1' : ∀ x, x ≠ 0 → ∀ n, 2 ≤ n → ∀ f ∈ Lie, ad x (pr n f) = 0 → pr n f = 0
  A2 : ∀ x y : W p, x.1 * y.2 - x.2 * y.1 ≠ 0 → ∀ f ∈ Lie, ∀ f' ∈ Lie,
    ad x (pr 1 f) = ad y (pr 1 f') → ∃ z, pr 1 f = ι z
  A4 : ∀ n, 2 ≤ n → ∀ z : L,
    (∀ x : W p, x.1 + x.2 ≠ 0 → ∃ c ∈ Lie, z = ad x (pr n c)) → z = 0

def LinData.le {p : ℕ} {L : Type u} [AddCommGroup L] [Module (ZMod p) L]
    (Λ : LinData p L) (n : ℕ) (f : L) : Prop := ∀ i, n < i → Λ.pr i f = 0

section Cocycle
variable {F : Type v'} [Group F] {G : Type w'} [Group G]

def IsCocycle (α : G →* MulAut F) (c : G → F) : Prop :=
  ∀ g h, c (g * h) = c g * α g (c h)

def tw (α : G →* MulAut F) (c : G → F) (f : F) (g : G) : F := f⁻¹ * c g * α g f

end Cocycle

structure Shadow {p : ℕ} {L : Type u} [AddCommGroup L] [Module (ZMod p) L]
    (Λ : LinData p L) (G : Type w') [Group G] where
  u : G → W p
  a : G → ZMod p
  A : G → L →ₗ[ZMod p] L
  u_mul : ∀ g h, u (g * h) = u g + u h
  a_mul : ∀ g h, a (g * h) = a g + a h
  A_deg : ∀ g n f, Λ.pr n (A g f) = A g (Λ.pr n f)
  A_plane : ∀ g x, A g (Λ.ι x) = a g • Λ.ι x

namespace Shadow
variable {p : ℕ} {L : Type u} [AddCommGroup L] [Module (ZMod p) L] {Λ : LinData p L}
  {G : Type w'} [Group G]

def d (s : Shadow Λ G) (g : G) (f : L) : L := s.A g f + Λ.ad (s.u g) f

end Shadow

end PadicSections
