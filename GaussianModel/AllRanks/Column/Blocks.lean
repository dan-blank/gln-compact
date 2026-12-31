import GaussianModel.AllRanks.Column.Level

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Grand.Column
open Matrix 𝔸
open GaussianFoundations.Ideles (Adele Idele arch)
open RamanujanBound.Cusp (GA global compArch)
open RamanujanBound.Cusp.Volume (corner coe_corner det_corner map_corner)
open Test (turn columns)
open Cusp (detNorm)

variable {n j D : ℕ} [HasField n] {R S K : Type} [CommRing R] [CommRing S] [Field K] [NumberField K]

@[simp] theorem detNorm_corner (a : Fin j) (z : Idele K) : detNorm (corner a z) = GaussianFoundations.Ideles.inorm z := by rw [Cusp.detNorm_apply, det_corner]

theorem compArch_corner (a : Fin j) {z : Idele K} (h : arch z.1 = 1) : compArch (corner a z) = 1 :=
  (map_corner ..).trans ((congrArg _ (Units.ext h)).trans (map_one _))

theorem global_corner (a : Fin j) (c : Kˣ) : global (corner a c) = corner a (GaussianFoundations.Ideles.diag c) := map_corner ..

def grow : GL (Fin j) R →* GL (Fin (j + 1)) R := Units.map
  { toFun A := of (Fin.snoc (fun a => Fin.snoc (A a) 0) (Fin.snoc 0 1))
    map_one' := by
      ext a c
      cases a using Fin.lastCases <;> cases c using Fin.lastCases <;> simp [one_apply, (Fin.castSucc_ne_last _).symm]
    map_mul' A B := by
      ext a c
      cases a using Fin.lastCases <;> cases c using Fin.lastCases <;> simp [mul_apply, Fin.sum_univ_castSucc] }

theorem val_grow (γ : GL (Fin j) R) : (grow γ).1 = of (Fin.snoc (fun a => Fin.snoc (γ.1 a) 0) (Fin.snoc 0 1)) := rfl

@[simp] theorem det_grow (γ : GL (Fin j) R) : (grow γ).det = γ.det := Units.ext <| by
  simp only [GeneralLinearGroup.val_det_apply]
  rw [det_succ_row _ (.last j), Fin.sum_univ_castSucc, show (grow γ).1.submatrix (Fin.last j).succAbove (Fin.last j).succAbove = γ.1 by ext; simp [val_grow]]
  simp [val_grow]

@[fun_prop] theorem continuous_grow [TopologicalSpace R] : Continuous (grow : GL (Fin j) R → _) := Units.continuous_map <| continuous_matrix fun a c => by
  cases a using Fin.lastCases <;> cases c using Fin.lastCases <;> simp [continuous_const]
  exact continuous_id.matrix_elem ..

@[simp] theorem detNorm_grow (γ : GA j K) : detNorm (grow γ) = detNorm γ := by simp only [Cusp.detNorm_apply, det_grow]
end Grand.Column
