import ArtinConjecture.AllFields.GaloisPoints.FramedLifting.HochschildObstruction
noncomputable section
namespace ArtinAllFields.Gal.Framed
open ArtinSoluble
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n t : ℕ} {A A' R : Type} [CommRing A] [CommRing A'] [CommRing R]

def DividesMatrix (π : A) (y : Mat n A) : Prop := ∃ z, y = π • z

theorem dividesMatrix_iff {π : A} {y : Mat n A} : DividesMatrix π y ↔ ∀ i l, π ∣ y i l :=
  ⟨by rintro ⟨z, rfl⟩ i l; exact ⟨_, rfl⟩, fun h => by choose z h using h; exact ⟨.of z, Matrix.ext h⟩⟩

theorem pow_sub_smul (π : A) (y k : Mat n A) (a : ℕ) : ∃ z, (y - π • k) ^ a = y ^ a + π • z := by
  induction a with
  | zero => exact ⟨0, by simp⟩
  | succ a ih =>
    obtain ⟨z, h⟩ := ih
    refine ⟨z * (y - π • k) - y ^ a * k, ?_⟩
    simp only [pow_succ, h, mul_sub, add_mul, smul_mul_assoc, mul_smul_comm]; module

structure Approx (S T : F.Lev) (r : F.G → Mat n A) (j₀ : F.Prime → Mat n A) (δ π : A) (x : F.G → Mat n A)
    (j : S.primes → Mat n A) (η : ↥(T.primes \ S.primes) → Fin (n + 1) → A) : Prop where
  sm : IsLocallyConstantOfLevel T.set fun g => x g - r g
  mul : ∀ g h, DividesMatrix π (x g * x h - x (g * h))
  frame : ∀ v : S.primes, ∀ g ∈ Dec v.1, DividesMatrix π (x g * j v - j v * r g)
  chart : ∀ w : ↥(T.primes \ S.primes), DividesMatrix π (x (tau w.1) - 1 - ∑ a, η w a • (x (frob w.1) - 1) ^ a.1)
  x_near : ∀ g, DividesMatrix δ (x g - r g)
  j_near : ∀ v, DividesMatrix δ (j v - j₀ v)
  η_near : ∀ w a, δ ∣ η w a

local macro "expand" : tactic =>
  `(tactic| (simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul]; module))

variable {S T : F.Lev} {r : F.G →* Mat n A} {j₀ : F.Prime → Mat n A} {δ π s : A} {x : F.G → Mat n A} {j : S.primes → Mat n A}
  {η : ↥(T.primes \ S.primes) → Fin (n + 1) → A} {φ : A →+* R}

theorem red_smul (φ : A →+* R) (a : A) (y : Mat n A) : φ.mapMatrix (a • y) = φ a • φ.mapMatrix y := by ext; simp

theorem DividesMatrix.red {y y' : Mat n A} (h : DividesMatrix δ (y - y')) (hδ : φ δ = 0) : φ.mapMatrix y = φ.mapMatrix y' := by
  obtain ⟨z, h⟩ := h
  rw [← sub_eq_zero, ← map_sub, h, red_smul, hδ, zero_smul]

theorem DividesMatrix.idem {a : A} {m : ℕ} {y : Mat n A} (h : DividesMatrix a (y - 1)) (h' : DividesMatrix (a ^ m) (y * y - y)) : DividesMatrix (a ^ m) (y - 1) := by
  obtain ⟨z, h⟩ := h
  let φ := Ideal.Quotient.mk (Ideal.span {a ^ m})
  have h0 : φ (a ^ m) = 0 := Ideal.Quotient.mk_singleton_self _
  have i : IsIdempotentElem (φ.mapMatrix y) := (map_mul _ _ _).symm.trans (h'.red h0)
  have nil : IsNilpotent (φ.mapMatrix (y - 1)) := ⟨m, by rw [← map_pow, h, _root_.smul_pow, red_smul, h0, zero_smul]⟩
  have : φ.mapMatrix (y - 1) = 0 := by
    rw [map_sub, map_one, ← neg_sub] at nil ⊢
    rw [i.one_sub.eq_zero_of_isNilpotent (isNilpotent_neg_iff.1 nil), neg_zero]
  exact dividesMatrix_iff.2 fun i l => (Ideal.Quotient.eq_zero_iff_dvd _ _).1 (congrFun₂ this i l)

theorem DividesMatrix.of_dvd {y : Mat n A} (h : DividesMatrix π y) (d : δ ∣ π) : DividesMatrix δ y := dividesMatrix_iff.2 fun i l => d.trans (dividesMatrix_iff.1 h i l)

end ArtinAllFields.Gal.Framed
