import ZilberPink.Siegel.HeightBound.Endomorphisms.Conjugation
set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink.SiegelHeightBound.G
open Matrix Complex Filter Topology Metric
open SiegelZilberPink.AxSchanuelOnArc (NN SymmetricCoordinateSpace sym upperTriangleCoords HS actV SiegelComplexStructureOfCoords spR AdR Fib Tot actF IsCov UpperHalfPlaneSet₃ kap Normal)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def tensorOrbit {G : Type} [Group G] (σ σ' : G →* Sp g) (A : Set G) (y : MatrixTensorSquare₂ g ℤ) : Set (MatrixTensorSquare₂ g ℤ) :=
  (fun γ => AdjointTensor (σ γ) * y * AdjointTensor (σ' γ)⁻¹) '' (Submonoid.closure A : Set G)
theorem adjointTensor_mul_mem_tensorOrbit {G : Type} [Group G] {σ σ' : G →* Sp g} {A : Set G} {y : MatrixTensorSquare₂ g ℤ} {γ : G}
    (h : γ ∈ Submonoid.closure A) : ∀ z ∈ tensorOrbit σ σ' A y, AdjointTensor (σ γ) * z * AdjointTensor (σ' γ)⁻¹ ∈ tensorOrbit σ σ' A y := by
  rintro _ ⟨δ, hδ, rfl⟩
  refine ⟨γ * δ, mul_mem h hδ, ?_⟩
  simp only [map_mul, _root_.mul_inv_rev, adjointTensor_mul, mul_assoc]
theorem mem_tensorOrbit_self {G : Type} [Group G] {σ σ' : G →* Sp g} {A : Set G} {y : MatrixTensorSquare₂ g ℤ} : y ∈ tensorOrbit σ σ' A y :=
  ⟨1, one_mem _, by simp [adjointTensor_one]⟩
theorem le_pow_succ_of_two_le {B : ℝ} (hB : 2 ≤ B) (c : ℕ) : B ≤ B ^ (c + 1) := le_self_pow₀ (by linarith) (by omega)

theorem adTensor_adjointAction (γ : Sp g) (x : Mat g ℝ) : adT (AdR ℝ γ x) = tR (AdjointTensor γ) * adT x * tR (AdjointTensor γ⁻¹) := by
  rw [tR_Ad, mul_assoc, tensorToReal_adjointTensor_mul_inv, mul_one]
theorem isSymplecticLie_map_intCast {x : Mat g ℤ} (h : IsSymplecticLie x) : IsSymplecticLie (x.map (Int.cast : ℤ → ℝ)) := by
  have h := congrArg (Int.castRingHom ℝ).mapMatrix h
  have hJ : (Int.castRingHom ℝ).mapMatrix (J (Fin g) ℤ) = J (Fin g) ℝ := by
    ext (i | i) (j | j) <;> simp [J, one_apply]
  rw [map_add, map_mul, map_mul, hJ, map_zero] at h
  exact h
theorem conj_sub {G : Type} [Group G] (σ : G →* Sp g) (γ T : G) :
    AdjointTensor (σ γ) * adT ((σ T).1 - 1) * AdjointTensor (σ γ)⁻¹ = adT ((σ (γ * T * γ⁻¹)).1 - 1) := by
  rw [adjointTensor_conj_adTensor, mul_sub, sub_mul, mul_one, symplectic_val_mul_inv, map_mul, map_mul, map_inv]; rfl
theorem cast_sub (γ : Sp g) : (γ.1 - 1).map (Int.cast : ℤ → ℝ) = spR ℝ γ - 1 := by
  have := map_sub (Int.castRingHom ℝ).mapMatrix γ.1 1
  rw [map_one] at this; exact this

def cmS (l : ℕ) (v : MatrixTensorSquare₂ g ℤ) : Subgroup (Sp g) where
  carrier := {δ | DvdEntries l (AdjointTensor δ * v - v * AdjointTensor δ)}
  one_mem' := fun a b => by simp [adjointTensor_one]
  mul_mem' {a b} ha hb := by
    change DvdEntries l _
    convert dvdEntries_add (dvdEntries_mul_left (AdjointTensor a) hb) (dvdEntries_mul_right ha (AdjointTensor b)) using 1
    rw [adjointTensor_mul]; noncomm_ring
  inv_mem' {a} ha := by
    change DvdEntries l _
    convert dvdEntries_neg (dvdEntries_mul_right (dvdEntries_mul_left (AdjointTensor a⁻¹) ha) (AdjointTensor a⁻¹)) using 1
    linear_combination (norm := noncomm_ring) adjointTensor_inv_mul a * v * AdjointTensor a⁻¹ - AdjointTensor a⁻¹ * v * adjointTensor_mul_inv a

section
variable {G : Type} [Group G] (ρ : Bool → G →* Sp g) (A : Set G)
def pairGenerators : Set (Sp g × Sp g) := {p | ∃ j, ∃ a ∈ A, (ρ j a, ρ false a) = p}
def pairOrbit : Set (MatrixTensorSquare₂ g ℤ) := tensorOrbit (MonoidHom.fst (Sp g) (Sp g)) (MonoidHom.snd _ _) (pairGenerators ρ A) 1
variable {ρ A}
theorem adjointTensor_mul_mem_pairOrbit (gen : Submonoid.closure A = ⊤) (j : Bool) (γ : G) :
    ∀ y ∈ pairOrbit ρ A, AdjointTensor (ρ j γ) * y * AdjointTensor (ρ false γ)⁻¹ ∈ pairOrbit ρ A := by
  have : Submonoid.closure A ≤ (Submonoid.closure (pairGenerators ρ A)).comap ((ρ j).prod (ρ false)) :=
    Submonoid.closure_le.2 fun a ha => Submonoid.subset_closure ⟨j, a, ha, rfl⟩
  have h : (ρ j γ, ρ false γ) ∈ Submonoid.closure (pairGenerators ρ A) := this (gen ▸ Submonoid.mem_top γ)
  have := adjointTensor_mul_mem_tensorOrbit (σ := MonoidHom.fst (Sp g) (Sp g)) (σ' := MonoidHom.snd _ _) (y := 1) h
  simp only [MonoidHom.coe_fst, MonoidHom.coe_snd] at this
  exact this
theorem pairOrbit_induction {P : MatrixTensorSquare₂ g ℤ → Prop} (h1 : P 1)
    (h : ∀ j a, ∀ y ∈ pairOrbit ρ A, P y → P (AdjointTensor (ρ j a) * y * AdjointTensor (ρ false a)⁻¹)) : ∀ y ∈ pairOrbit ρ A, P y := by
  rintro _ ⟨p, hp, rfl⟩
  induction hp using Submonoid.closure_induction_left with
  | one => simpa only [map_one, inv_one, adjointTensor_one, mul_one] using h1
  | mul_left x hx p hp ih =>
    obtain ⟨j, a, -, rfl⟩ := hx
    have := h j a _ ⟨p, hp, rfl⟩ ih
    simp only [MonoidHom.coe_fst, MonoidHom.coe_snd, Prod.fst_mul, Prod.snd_mul, _root_.mul_inv_rev, adjointTensor_mul,
      mul_assoc] at this ⊢
    exact this
theorem dvdEntries_commutator_of_mem_pairOrbit {l : ℕ} {v v' : MatrixTensorSquare₂ g ℤ}
    (hl : ∀ γ, DvdEntries l (AdjointTensor (ρ true γ * (ρ false γ)⁻¹) * v - v' * AdjointTensor (ρ true γ * (ρ false γ)⁻¹))) :
    ∀ y ∈ pairOrbit ρ A, DvdEntries l (y * v - v * y) := by
  have h1 := hl 1
  simp only [map_one, inv_one, mul_one, adjointTensor_one, one_mul] at h1
  have d : ∀ j γ, ρ j γ * (ρ false γ)⁻¹ ∈ cmS l v := by
    rintro (_ | _) γ
    · rw [mul_inv_cancel]; exact one_mem _
    · have := dvdEntries_sub (hl γ) (dvdEntries_mul_right h1 (AdjointTensor (ρ true γ * (ρ false γ)⁻¹)))
      rw [sub_mul, sub_sub, add_sub_cancel] at this
      exact this
  have k := pairOrbit_induction (ρ := ρ) (A := A) (P := fun y => ∃ δ, y = AdjointTensor δ ∧ ∀ α, ρ false α * δ * (ρ false α)⁻¹ ∈ cmS l v)
    ⟨1, adjointTensor_one.symm, fun α => by rw [mul_one, mul_inv_cancel]; exact one_mem _⟩ (by
      rintro j a _ - ⟨δ, rfl, ih⟩
      refine ⟨ρ j a * δ * (ρ false a)⁻¹, by rw [adjointTensor_mul, adjointTensor_mul], fun α => ?_⟩
      have e : ρ false α * (ρ j a * δ * (ρ false a)⁻¹) * (ρ false α)⁻¹ = (ρ j α * (ρ false α)⁻¹)⁻¹ *
          (ρ j (α * a) * (ρ false (α * a))⁻¹) * (ρ false (α * a) * δ * (ρ false (α * a))⁻¹) := by
        simp only [map_mul]; group
      rw [e]
      exact mul_mem (mul_mem (inv_mem (d j α)) (d j (α * a))) (ih (α * a)))
  intro y hy
  obtain ⟨δ, rfl, h⟩ := k y hy
  have := h 1
  rw [map_one, inv_one, mul_one, one_mul] at this
  exact this
end

end SiegelZilberPink.SiegelHeightBound.G
