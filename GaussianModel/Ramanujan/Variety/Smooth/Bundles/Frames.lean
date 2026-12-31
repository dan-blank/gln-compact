import GaussianModel.Ramanujan.Variety.Smooth.VectorBundle
import GaussianModel.Ramanujan.Variety.Points.Ample

noncomputable section
namespace RamanujanBound.Variety
open CategoryTheory Filter TensorProduct
variable {k k' : Type} [CommRing k] [CommRing k'] {X : Variety k} {Y : Variety k'} {S : Set X.Point} {x : X.Point} {M : X.Mod}

namespace Map
variable (f : Map Y X) (c : M →ₗ[X.A] X.A)

def pullCovector : f.Pull M →ₗ[Y.A] Y.A := f.descLin (f.ring.toSemilinearMap.comp c)

@[simp] theorem pullCovector_toPull (m : M) : f.pullCovector c (f.toPull M m) = f.ring (c m) := f.descLin_toPull _ m

theorem pullCovector_mem {g : X.G} (h : c ∈ M.homDeg X.O g) : f.pullCovector c ∈ (f.pull M).homDeg Y.O (f.deg g) := fun _ _ hm =>
  f.pull_induction hm (fun _ e _ hb m hm p => by simpa [← p, add_assoc] using Y.mul_mem hb (f.map_mem (h e m hm)) rfl)
    fun _ _ p q => by simpa using add_mem p q

end Map

namespace Mod.Frame
variable {s : X.Form} {ι : Type} [Fintype ι] (F : M.Frame s ι)

def toFree : M ⟶ X.free fun i => s.deg - F.deg i :=
  ⟨(Finsupp.linearEquivFunOnFinite X.A X.A ι).symm.toLinearMap ∘ₗ .pi F.coord, fun h => (Submodule.mem_iInf _).2 fun i => F.coord_mem i _ _ h⟩

def ofFree : (X.free fun i => s.deg - F.deg i) ⟶ M.twist s.deg :=
  ⟨Finsupp.linearCombination X.A F.vec, fun h => Submodule.sum_mem _ fun i _ => M.smul_mem' ((Submodule.mem_iInf _).1 h i) (F.vec_mem i) (by simp [add_assoc])⟩

@[simp] theorem toFree_apply (m : M) (i : ι) : F.toFree m i = F.coord i m := rfl
theorem ofFree_apply (c : ι →₀ X.A) : F.ofFree c = ∑ i, c i • F.vec i := Finsupp.sum_fintype _ _ (by simp)
@[simp] theorem ofFree_toFree_apply (m : M) : F.ofFree (F.toFree m) = s.val • m := (F.ofFree_apply _).trans (F.sum_coord m)
theorem coord_sum (c : ι → X.A) (i : ι) : F.coord i (∑ j, c j • F.vec j) = s.val * c i := by
  rw [map_sum, Fintype.sum_eq_single i fun j n => by simp [F.coord_ne n.symm]]
  simp [F.coord_self, mul_comm]

@[simp] theorem toFree_ofFree_apply (c : ι →₀ X.A) : F.toFree (F.ofFree c) = s.val • c := by
  rw [ofFree_apply]; exact Finsupp.ext (F.coord_sum c)

@[simps] def mul (t : X.Form) : M.Frame (s * t) ι :=
  ⟨F.deg, F.vec, fun i => t.val • F.coord i, F.vec_mem, fun i g m h => X.mul_mem t.mem (F.coord_mem i g m h) (by rw [Form.deg_mul]; abel),
    fun m => by simp [mul_comm s.val, mul_smul, ← Finset.smul_sum, F.sum_coord], by simp [F.coord_self, mul_comm], fun n => by simp [F.coord_ne n]⟩

@[simps] def twist (g : X.G) : (M.twist g).Frame s ι :=
  ⟨fun i => F.deg i - g, F.vec, F.coord, fun i => M.mem_of_eq (F.vec_mem i) (by abel), fun i _ m h => X.O.mem_of_eq (F.coord_mem i _ m h) (by abel),
    F.sum_coord, F.coord_self, F.coord_ne⟩

@[simps] def pull (f : Map Y X) : (f.pull M).Frame (f.form s) ι where
  deg i := f.deg (F.deg i)
  vec i := f.toPull M (F.vec i)
  coord i := f.pullCovector (F.coord i)
  vec_mem i := f.toPull_mem (F.vec_mem i)
  coord_mem i := by simpa using f.pullCovector_mem _ (F.coord_mem i)
  sum_coord m := by
    have : ∑ i, (f.pullCovector (F.coord i)).smulRight (f.toPull M (F.vec i)) = f.ring s.val • LinearMap.id :=
      Map.Pull.ext f fun m => by simpa using congr(f.toPull M $(F.sum_coord m))
    simpa using congr($this m)
  coord_self := by simp [F.coord_self]
  coord_ne n := by simp [F.coord_ne n]

theorem isoOn : X.IsoOn s.chart F.toFree.hom := fun x hx =>
  ⟨x.injective_iff.2 fun m z => ⟨_, hx, by rw [← F.ofFree_toFree_apply, z, map_zero]⟩, x.surjective_iff.2 fun c => ⟨_, hx, _, F.toFree_ofFree_apply c⟩⟩

include F
theorem flatOn : X.FlatOn s.chart M := F.isoOn.flatOn_iff.2 flatOn_of_flat
theorem freeRank (hx : s.val ∉ x.ideal) : x.freeRank M = Fintype.card ι := (F.isoOn.freeRank_eq hx).trans (x.freeRank_basis Finsupp.basisSingleOne)

end Mod.Frame

variable [IsNoetherianRing X.A] [Module.Finite X.A M]

end RamanujanBound.Variety
