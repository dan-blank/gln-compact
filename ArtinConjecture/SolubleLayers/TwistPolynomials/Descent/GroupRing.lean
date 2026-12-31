import ArtinConjecture.SolubleLayers.TwistPolynomials.Descent.Traces
noncomputable section
namespace ArtinSoluble.G.Descent
open Finset Matrix Charts
open MvPowerSeries (coeff)
set_option linter.unusedSectionVars false
variable {ι κ μ Δ R S S' : Type} [CommRing R] [CommRing S] [CommRing S'] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype Δ] [DecidableEq Δ]

variable [CommGroup Δ]

def reg : MonoidAlgebra S Δ →+* Matrix Δ Δ S where
  toFun x := of fun g h => x.coeff (g⁻¹ * h)
  map_one' := by ext g h; simp [MonoidAlgebra.one_def, Finsupp.single_apply, one_apply, eq_inv_mul_iff_mul_eq]
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' x y := by
    ext g h
    rw [of_apply, MonoidAlgebra.coeff_mul_apply_left, Finsupp.sum_fintype _ _ (by simp), mul_apply]
    exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun k => by simp [mul_assoc]

@[simp] theorem reg_apply (x : MonoidAlgebra S Δ) (g h) : reg x g h = x.coeff (g⁻¹ * h) := rfl

def ofFun (a : Δ → S) : MonoidAlgebra S Δ := ⟨Finsupp.equivFunOnFinite.symm a⟩

@[simp] theorem coeff_ofFun (a : Δ → S) (d) : (ofFun a).coeff d = a d := rfl

def at' (ν : Δ →* Sˣ) : MonoidAlgebra S Δ →ₐ[S] S := MonoidAlgebra.lift S S Δ ((Units.coeHom S).comp ν)

theorem at_apply (ν : Δ →* Sˣ) (x : MonoidAlgebra S Δ) : at' ν x = ∑ d, x.coeff d * ν d := by
  rw [at', MonoidAlgebra.lift_apply, Finsupp.sum_fintype _ _ (by simp)]; rfl

variable {p : ℕ} [Fact p.Prime]

def push (N : Matrix (ι × Δ) (ι × Δ) S) : Matrix ι ι S := of fun i j => ∑ d, N (i, 1) (j, d)

variable {N : Matrix (ι × Δ) (ι × Δ) S}

structure Tower (a : Finset ι → MonoidAlgebra S Δ) (A' : Finset (ι × Δ) → S) : Prop where
  one : a ∅ = 1
  one' : A' ∅ = 1
  trace : ∀ i m, (coeff m (logDerivSeries id a i)).coeff 1 = coeff m (logDerivSeries Prod.fst A' (i, 1))
  gen : ∀ q, ∃ (δ : Δ) (u : _), (∀ g, ∃ n : ℕ, δ ^ n = g) ∧ IsUnit (at' 1 u) ∧ a {q} = (MonoidAlgebra.of S Δ δ - 1) * u

theorem aug_map (f : S →+* S') (x : MonoidAlgebra S Δ) : at' 1 (MonoidAlgebra.mapRingHom Δ f x) = f (at' 1 x) := by simp [at_apply]

variable {a : Finset ι → MonoidAlgebra S Δ} {A' : Finset (ι × Δ) → S}

theorem Tower.map (h : Tower a A') (f : S →+* S') : Tower (fun J => MonoidAlgebra.mapRingHom Δ f (a J)) fun J => f (A' J) where
  one := by rw [h.one, map_one]
  one' := by rw [h.one', map_one]
  trace i m := by rw [← map_coeff_logDeriv _ _ h.one, ← map_coeff_logDeriv _ _ h.one', MonoidAlgebra.coeff_mapRingHom, h.trace]
  gen q := by
    obtain ⟨δ, u, h1, h2, h3⟩ := h.gen q
    exact ⟨δ, MonoidAlgebra.mapRingHom Δ f u, h1, aug_map f u ▸ h2.map f, by simp [h3]⟩

end ArtinSoluble.G.Descent
