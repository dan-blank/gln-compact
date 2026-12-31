import GaussianModel.SteinbergRankThree.ArithmeticGroup.Places.CommutingPlaces
import GaussianModel.SteinbergRankThree.ArithmeticGroup.Places.RealPlaces

noncomputable section

namespace SteinbergRankThree

open NumberField IsDedekindDomain GaussianFoundations.Ideles Filter Topology
open scoped MatrixGroups

variable [Datum]

theorem exists_realSplit (w : InfinitePlace E) : ∃ s : Split ℝ, ∀ r, s.val r = (Away.inf r).1 ⟨w, IsTotallyReal.isReal w⟩ := Places.exists_realSplit _

def realSplit (w : InfinitePlace E) : Split ℝ := (exists_realSplit w).choose

theorem val_realSplit (w r) : (realSplit w).val r = (Away.inf r).1 ⟨w, IsTotallyReal.isReal w⟩ := (exists_realSplit w).choose_spec r

theorem realSplit_apart {w w'} (h : w ≠ w') : (realSplit w).Apart (realSplit w') := by
  classical
  have := (realSplit w').val_eq_zero (r := Away.proj lam (withArch (fun u => if w = u.1 then 1 else 0, 0) 0)) |>.1 (by simp [val_realSplit, h])
  simpa [val_realSplit, Split.Apart] using congrArg (realSplit w).val this

theorem fin_realSplit_idem {v} (h w) : Away.fin v h (realSplit w).idem = 0 := by
  simpa using congrArg (Away.fin v h) ((realSplit w).val_eq_zero (r := 1 - Addr.realUnit) |>.1 (by simp [val_realSplit]))

theorem realSplit_ne {w w'} (h : w ≠ w') (m) : (realSplit w).mat ((realSplit w').single m) = 0 := (realSplit_apart h).mat_single m

theorem Scal.ext_real {a b : Scal} (r : ∀ w, (realSplit w).val a = (realSplit w).val b) (f : ∀ v h, Away.fin v h a = Away.fin v h b) : a = b :=
  Scal.ext (Places.inf_ext (by simpa only [val_realSplit] using r)) f

theorem sum_realSplit_idem : ∑ w, (realSplit w).idem = Addr.realUnit := Scal.ext_real (fun w => by
  rw [map_sum, Fintype.sum_eq_single w fun _ n => realSplit_apart n.symm, Split.val_idem]; simp [val_realSplit]) (by simp [fin_realSplit_idem])

def realMat : Addr →+* (InfinitePlace E → M3 ℝ) := RingHom.pi fun w => (realSplit w).mat

private theorem mat_sum (m : InfinitePlace E → M3 ℝ) (w) : (realSplit w).mat (∑ u, (realSplit u).single (m u)) = m w := by
  rw [map_sum, Fintype.sum_eq_single w fun _ n => realSplit_ne n.symm _, Split.mat_single]

def realAddr : (InfinitePlace E → M3 ℝ) →ₙ+* Addr where
  toFun m := ∑ w, (realSplit w).single (m w)
  map_zero' := by simp
  map_add' := by simp [Finset.sum_add_distrib]
  map_mul' a b := by simp only [Finset.sum_mul, Split.single_mul, mat_sum, Pi.mul_apply]

@[simp] theorem realMat_realAddr (m) : realMat (realAddr m) = m := funext (mat_sum m)

theorem realAddr_realMat (x) : realAddr (realMat x) = Addr.realUnit • x := by
  rw [← sum_realSplit_idem, Finset.sum_smul]; exact Finset.sum_congr rfl fun w _ => Split.single_mat ..

theorem realMat_eq_zero {x} : realMat x = 0 ↔ x ∈ Addr.finite := by
  rw [Addr.mem_finite, ← realAddr_realMat, map_eq_zero_iff _ (Function.LeftInverse.injective realMat_realAddr)]

@[simp] theorem Addr.fin_realAddr {v} (h m) : fin v h (realAddr m) = 0 := by rw [← realMat_realAddr m, realAddr_realMat]; simp

theorem Addr.ext_real {x y} (r : realMat x = realMat y) (f : ∀ v h, fin v h x = fin v h y) : x = y := ext_fin (by simp only [← realAddr_realMat, r]) f

@[fun_prop] theorem continuous_realMat : Continuous realMat := continuous_pi fun w => (realSplit w).continuous_mat

@[fun_prop] theorem continuous_realAddr : Continuous realAddr :=
  show Continuous fun m : InfinitePlace E → M3 ℝ => ∑ w, (realSplit w).single (m w) by fun_prop

abbrev ArchimedeanGroup₂ := InfinitePlace E → SL(3, ℝ)

def G.realPart : G →* ArchimedeanGroup₂ := MonoidHom.pi fun w => (realSplit w).slAt

theorem G.exists_real : ∃ f : ArchimedeanGroup₂ →* G, ∀ g, (f g).1.1 = 1 + realAddr fun w => (g w).1 - 1 := by
  have k (g : ArchimedeanGroup₂) : realMat (1 + realAddr fun w => (g w).1 - 1) = fun w => (g w).1 := funext fun w => by simp
  let f : ArchimedeanGroup₂ →* Addr := ⟨⟨fun g => 1 + realAddr fun w => (g w).1 - 1, Addr.ext_real (by rw [k, map_one]; rfl) (by simp)⟩,
    fun a b => Addr.ext_real (by simp only [map_mul, k]; rfl) (by simp)⟩
  refine ⟨f.toHomUnits.codRestrict _ fun g => mem_G.2 (Scal.ext_real (fun w => ?_) fun v h => ?_), fun _ => rfl⟩
  · rw [← Split.det_mat, map_one]; exact (congrArg _ (congrFun (k g) w)).trans (g w).2
  · simp [← Addr.reducedNorm_fin, f]

def G.real : ArchimedeanGroup₂ →* G := exists_real.choose

theorem G.val_real (g) : (real g).1.1 = 1 + realAddr fun w => (g w).1 - 1 := exists_real.choose_spec g
@[simp] theorem G.fin_real {v} (h g) : Addr.fin v h (real g).1.1 = 1 := by simp [val_real]

@[simp] theorem G.realPart_real (g) : realPart (real g) = g := funext fun w => Subtype.ext <| show realMat (real g).1.1 w = _ by simp [val_real]

@[fun_prop] theorem G.continuous_real : Continuous real := by
  have : Continuous fun g => (real g).1.1 := by simp only [val_real]; fun_prop
  exact continuous_induced_rng.2 (Units.continuous_iff.2 ⟨this, by simpa [Function.comp_def] using this.comp continuous_inv⟩)

@[fun_prop] theorem G.continuous_realPart : Continuous realPart := continuous_pi fun w => (realSplit w).continuous_slAt

end SteinbergRankThree
