import AnabelianGeometry.Foundations.ModuliSpaces.LimitsOfCurves.LimitGenus

noncomputable section

namespace PadicSections
namespace G
namespace ModCC7B

open B UltralimitFunctionField FrattiniFrame FamilyLimitIsomorphism

variable {F : Fam} {U : Ultrafilter ℕ} {ix : ℕ → F.I}

theorem mk_smul (c : ∀ i, F.k) (f : ∀ i, F.L (ix i)) :
    (UltralimitFunctionField.mk U c : UP U (kS F)) • (UltralimitFunctionField.mk U f : UP U (GeneralFunctionFieldSequence F ix)) = UltralimitFunctionField.mk U (fun i => c i • f i) := by
  rw [Algebra.smul_def, ModCC7A.alg_mk, ← LimitValuationOrder.mk_mul]
  congr 1
  funext i
  rw [Algebra.smul_def]

theorem rep (D : GeneralUltralimitData F U ix) (c : ∀ i, HPlace F.k (F.L (ix i))) (j : ℕ) (w : ∀ i, F.L (ix i))
    (hw : ∀ i, HR.PoleEx (c i) j (w i) ∨ (w i = 0 ∧ ∀ f, ¬ HR.PoleEx (c i) j f)) :
    ∃ z : D.Sf, D.iota z = UltralimitFunctionField.mk U w := by
  obtain ⟨hs, -, -, -, -, -, -, -, hran, -, -⟩ := D.lay
  by_cases hp : ∀ᶠ i in (U : Filter ℕ), HR.PoleEx (c i) j (w i)
  · have : UltralimitFunctionField.mk U w ∈ BoundedDegreeClasses (k := kS F) U := ⟨w, rfl, j, hp.mono fun i hi => by
      have := (hs i).1
      exact (OnePlaceRiemannRochSpace.fdeg_eq_of_mem_LSp_of_notMem (hs i).1 (hs i).2.1 (hs i).2.2 hi.1 hi.2).le⟩
    rw [← hran] at this
    exact this
  · have hz : ∀ᶠ i in (U : Filter ℕ), w i = 0 := by
      filter_upwards [Ultrafilter.eventually_not.2 hp] with i hi
      exact ((hw i).resolve_left hi).1
    exact ⟨0, by rw [map_zero, eq_comm, LimitValuationOrder.mk_eq_zero_iff]; exact hz⟩

end ModCC7B
end G
end PadicSections
