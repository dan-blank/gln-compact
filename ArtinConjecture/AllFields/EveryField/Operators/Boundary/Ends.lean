import ArtinConjecture.AllFields.EveryField.Operators.Boundary.ArbitraryFace
import ArtinConjecture.AllFields.EveryField.PatchedComplexes.OpenFace.PrincipalSeriesProduct
noncomputable section
open scoped Classical TensorProduct
namespace ArtinAllFields.EF.Op.Bd
open Matrix Ch ArtinAllFields.Cx
variable {p n : ℕ} [Fact p.Prime] {K R B : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [CommRing B] {X : Side p K} {b : Bool} {S S' : Set (Pl K)}
namespace One

def col (w : Fin n × Fin 1 → B) (i : Fin n) : B := w (i, 0)

theorem rad_eq (w : Fin n × Fin 1 → B) : rad b w = Cx.rad b (col w) := Units.ext <| by
  have : mat w = replicateCol _ (col w) := by ext i j; rw [Subsingleton.elim j 0]; rfl
  simp only [rad, radMat, this]; rfl

theorem levi_eq (m : LeviGroup n 1 B) : levi m = Cx.levi m := Units.ext rfl
theorem cell_eq (w) (m : LA n 1 K) : cell X b w m = X.cell b (col w) m := by rw [cell, rad_eq, levi_eq]; rfl
theorem wt_eq (m : LA n 1 K) : cellWt R X S b m = X.cellWt R S b m := by rw [cellWt_eq, pow_one]; rfl
theorem sub_eq : endSub n 1 K b = Cx.endSub n K b := by simp only [endSub, Cx.endSub, endType, Cx.endType, Nat.Ico_succ_singleton]

theorem split_par (w) (m : LeviGroup n 1 B) : Cx.split b (rad b w * levi m) = (col w, m) := by rw [rad_eq, levi_eq, Lc.split_eq]

theorem triv (F : CoordSubspace K 1) : F = ⊥ ∨ F = ⊤ := (is_simple_module_of_finrank_eq_one (K := K) (A := K) (V := Fin 1 → K) (by simp)).eq_bot_or_eq_top F

def pl (v : SubspaceFlagVertex K n × SubspaceFlagVertex K 1) : SubspaceFlagVertex K n × SubspaceFlagVertex K 1 := (v.1, .plain v.2.g)

theorem leviVertex_eq_of_endSub_mem_flag {v : SubspaceFlagVertex K (n + 1)} (h : endSub n 1 K b ∈ v.fl) : Cx.leviVertex₂ b v = pl (leviVertex b v) := by
  obtain ⟨w, m, e⟩ := (Sh.Face.mem_par_end b).1 (Lc.toPar_mem (endSub n 1 K b) v.g)
  simp only [Cx.leviVertex₂, leviVertex, pl, ← sub_eq, Sh.Face.endVx_eq h, if_pos h, Vx.map, e, split_par, split_eq]; rfl

def cols (T : Set (Pl K)) : supportedOnPlaces (Fin n × Fin 1) T ≃ₜ supportedOnPlaces (Fin n) T where
  toFun w := ⟨col w.1, w.2.elim fun z e => ⟨col z, congrArg col e⟩⟩
  invFun w := ⟨w.1 ∘ Prod.fst, w.2.elim fun z e => ⟨z ∘ Prod.fst, congrArg (· ∘ Prod.fst) e⟩⟩
  left_inv w := Subtype.ext (funext fun _ => congrArg w.1 (Prod.ext rfl (Subsingleton.elim _ _)))
  continuous_toFun := continuous_induced_rng.2 <| continuous_pi fun i => continuous_pi_iff.1 (continuous_subtype_val (p := (· ∈ supportedOnPlaces (Fin n × Fin 1) T))) (i, 0)
  continuous_invFun := continuous_induced_rng.2 <| continuous_pi fun i => continuous_pi_iff.1 (continuous_subtype_val (p := (· ∈ supportedOnPlaces (Fin n) T))) i.1

theorem val_cols {T : Set (Pl K)} (w) : (cols (n := n) T w).1 = col w.1 := rfl

end One

end ArtinAllFields.EF.Op.Bd
