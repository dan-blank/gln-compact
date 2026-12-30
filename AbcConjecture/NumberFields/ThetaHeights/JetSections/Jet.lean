module
public import Mathlib

@[expose] public section

namespace AbcNumberFields.ThetaHeights.Section

def carry (p : ℕ) {K : Type*} [CommRing K] (a b : K) : K :=
  ∑ i ∈ Finset.Ioo 0 p, a ^ i * b ^ (p - i) * ((p.choose i / p : ℕ) : K)

structure IsJet (p : ℕ) {A K : Type*} [CommRing A] [CommRing K] (π : A →+* K) (ε : K)
    (δ : A → K) : Prop where
  map_add : ∀ a b, δ (a + b) = δ a + δ b - ε * carry p (π a) (π b)
  map_mul : ∀ a b, δ (a * b) = π a ^ p * δ b + π b ^ p * δ a

variable {p : ℕ} {A A' K K' : Type*} [CommRing A] [CommRing A'] [CommRing K] [CommRing K']

theorem map_carry (φ : K →+* K') (a b : K) : φ (carry p a b) = carry p (φ a) (φ b) := by
  simp [carry]

theorem carry_zero_left (b : K) : carry p 0 b = 0 :=
  Finset.sum_eq_zero fun i hi => by
    rw [zero_pow (Finset.mem_Ioo.1 hi).1.ne', zero_mul, zero_mul]

namespace IsJet

variable {π : A →+* K} {ε ε' : K} {δ δ' : A → K}

theorem map_zero (h : IsJet p π ε δ) : δ 0 = 0 := by
  have := h.map_add 0 0
  rw [add_zero, π.map_zero, carry_zero_left, mul_zero, sub_zero] at this
  exact left_eq_add.1 this

theorem add (h : IsJet p π ε δ) (h' : IsJet p π ε' δ') :
    IsJet p π (ε + ε') fun a => δ a + δ' a :=
  ⟨fun a b => by rw [h.map_add, h'.map_add]; ring, fun a b => by rw [h.map_mul, h'.map_mul]; ring⟩

theorem sub (h : IsJet p π ε δ) (h' : IsJet p π ε' δ') :
    IsJet p π (ε - ε') fun a => δ a - δ' a :=
  ⟨fun a b => by rw [h.map_add, h'.map_add]; ring, fun a b => by rw [h.map_mul, h'.map_mul]; ring⟩

theorem sum {ι : Type*} (s : Finset ι) (t w : ι → K) (γ : ι → A → K)
    (h : ∀ i ∈ s, IsJet p π (w i) (γ i)) :
    IsJet p π (∑ i ∈ s, t i * w i) fun a => ∑ i ∈ s, t i * γ i a := by
  refine ⟨fun a b => ?_, fun a b => ?_⟩
  · rw [Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i hi => by rw [(h i hi).map_add]; ring
  · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi => by rw [(h i hi).map_mul]; ring

theorem comp (h : IsJet p π ε δ) (ψ : A' →+* A) : IsJet p (π.comp ψ) ε fun a => δ (ψ a) :=
  ⟨fun a b => by rw [ψ.map_add, h.map_add]; rfl, fun a b => by rw [ψ.map_mul, h.map_mul]; rfl⟩

theorem map (h : IsJet p π ε δ) (φ : K →+* K') : IsJet p (φ.comp π) (φ ε) fun a => φ (δ a) :=
  ⟨fun a b => by simp [h.map_add, map_carry], fun a b => by simp [h.map_mul]⟩

end IsJet

end AbcNumberFields.ThetaHeights.Section
