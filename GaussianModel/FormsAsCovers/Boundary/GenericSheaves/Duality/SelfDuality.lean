import GaussianModel.FormsAsCovers.Boundary.GenericSheaves.Duality.DualLattice
import GaussianModel.FormsAsCovers.Boundary.GenericSheaves.Duality.ExchangedCoordinates
import GaussianModel.FormsAsCovers.Boundary.GenericSheaves.Duality.LocalAgreement

noncomputable section

namespace FormsAsCovers.Boundary.Long.Mirror

open Grand Grand.𝔸 Grand.Limit NumberField Filter Topology FormsAsCovers.Tests FormsAsCovers.Tests.Global Space
open FormsAsCovers.Tube hiding fibre
open FinitePlaceVanishing (sight density density_pos)
open scoped Matrix Matrix.Norms.Operator
open MvPolynomial (X)

variable {n N : ℕ} {P : Type} [Divisors P] {S : Set P} {c c' : P → Chain n} {τ τ' : P → ℝ → ℝ} {D u B B' : S → ℝ} {σ s : ℝ}

def trapezoidBump (s : ℝ) : ℝ := max 0 (min 1 (4 - 12 * |s|))

variable [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero N] [NeZero n] (K : Charts S c τ N) (K' : Charts S c' τ' N) {i j : frames n} {p : S}

abbrev frame (i : frames n) (p : S) : Global.Frame n := move i.1 ((K.patch i).label p)

def near (σ : ℝ) (i : frames n) (p : S) : ℝ := trapezoidBump (spot (K.point i p) - σ) * (K.patch i).e p

variable (S c c') in
def Dual : Prop := ∀ p : S, (c p).IsFixed ∧ c' p = (c p).fieldMirror

theorem Dual.symm (h : Dual S c c') : Dual S c' c := fun p => by rw [(h p).2]; exact ⟨(h p).1.isFixed_fieldMirror, (Chain.fmirror_fmirror _).symm⟩

variable {f f' : Lattices n N → ℝ}

variable (σ f f') in
structure Match : Prop where
  near {z} : f z ≠ 0 → |spot z - σ| ≤ 1 / 4
  near' {z} : f' z ≠ 0 → |spot z - -σ| ≤ 1 / 4
  eq : ∀ x ∈ frames n, f' (span N (flip x)) = (-density x.1)⁻¹ ^ (frank n - 1) * f (span N x)

theorem Match.symm (h : Match σ f f') : Match (-σ) f' f := ⟨h.near', by simpa only [neg_neg] using @h.near, fun x m => by
  have := h.eq _ (flip_mem m)
  rw [flip_flip, density_flip] at this
  rw [this, ← mul_assoc, ← mul_pow]; simp [(density_pos x.1).ne']⟩

end FormsAsCovers.Boundary.Long.Mirror
