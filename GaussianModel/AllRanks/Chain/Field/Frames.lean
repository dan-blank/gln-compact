import GaussianModel.AllRanks.Chain.Linear
import GaussianModel.AllRanks.RestrictionOfScalars.LinearDirections

noncomputable section

namespace Grand

open NumberField 𝔸 Filter
open Matrix hiding vec

variable {n j j' : ℕ} {N : Window}

namespace Chain.Frames

theorem map_cast {k l : ℕ} {R S : Type} [Ring R] [Ring S] (A : Matrix (Fin k) (Fin l) ℤ) (f : R →+* S) : (A.map (Int.cast : ℤ → R)).map f = A.map Int.cast := by
  ext; simp

theorem cast_mul {R : Type} [Ring R] (A B : Matrix (Fin j) (Fin j) ℤ) : (A * B).map (Int.cast : ℤ → R) = A.map (Int.cast : ℤ → R) * B.map (Int.cast : ℤ → R) :=
  Matrix.map_mul (f := Int.castRingHom R)

variable [HasField n] {a : Fld n} {A : Matrix (Fin n) (Fin n) ℤ}

theorem multIn_of_cast (e : A.map (Int.cast : ℤ → ℚ) = mult n a) (R : Type) [CommRing R] [Algebra ℚ R] : multIn n R a = A.map Int.cast := by
  rw [multIn_eq, ← e, map_cast]

end Chain.Frames

open Chain.Frames

variable [HasField n] {ρ : Fld n →ₐ[ℚ] Matrix (Fin j) (Fin j) ℚ} {w : InfinitePlace (Fld n)}

theorem BlurredBall.IsLinear.flow {b : BlurredBall n j} (h : b.IsLinear ρ w) (r) : (b.flow r).IsLinear ρ w :=
  ⟨⟨h.g_mul, fun a => by simp only [BlurredBall.flow, BallForms.flow, Matrix.mul_smul, Matrix.smul_mul, h.q_eq]; exact smul_comm ..,
    fun a => by simp only [BlurredBall.flow, BallForms.flow, Matrix.mul_smul, Matrix.smul_mul, h.q'_eq]; exact smul_comm ..⟩, h.fin_eq⟩

theorem BlurredBall.IsLinear.exists_int {b : BlurredBall n j} (h : b.IsLinear ρ w) {a} {A : Matrix (Fin n) (Fin n) ℤ} (e : A.map (Int.cast : ℤ → ℚ) = mult n a) :
    ∃ R : Matrix (Fin j) (Fin j) ℤ, R.map (Int.cast : ℤ → ℚ) = ρ a ∧ b.gf * R.map (Int.cast : ℤ → Zhat) = A.map (Int.cast : ℤ → Zhat) * b.gf := by
  have ex (i) : ∃ m : Fin j → ℤ, ρ a *ᵥ Pi.single i 1 = fun k => 1 * (m k : ℚ) := b.fin_mem_lattice.1 <| by
    rw [h.fin_eq, multIn_of_cast e]
    exact mulVec_mem_of_integral (fun _ _ => intCast_mem _ _) (b.fin_mem_lattice.2 ⟨Pi.single i 1, by ext; simp [Pi.single_apply]⟩)
  choose R k using ex
  have k : (of R)ᵀ.map (Int.cast : ℤ → ℚ) = ρ a := by ext l i; simpa using (congrFun (k i) l).symm
  refine ⟨_, k, Matrix.ext fun l i => Subtype.ext ?_⟩
  have := congrFun (h.fin_eq a (Pi.single i 1)) l
  rw [multIn_of_cast e, ← k] at this
  simpa [fin_apply, mul_apply, mulVec, dotProduct, Pi.single_apply, apply_ite (algebraMap ℚ 𝔸f)] using this

theorem BlurredBall.IsLinear.frame {b : BlurredBall n j} (h : b.IsLinear ρ w) (N) : (b.frame N).IsLinear ρ w :=
  ⟨h.forms, fun e => (h.exists_int e).imp fun R k => ⟨k.1, fun t x m => by
    have := congrArg (·.map N.residue) k.2
    simp only [Matrix.map_mul, map_cast] at this
    simp only [BlurredBall.frame, AddSubgroup.mem_bot] at m ⊢
    rw [m, add_zero, mulVec_mulVec, mulVec_mulVec, this, sub_self]⟩⟩

namespace FramedBall

end Grand.FramedBall
