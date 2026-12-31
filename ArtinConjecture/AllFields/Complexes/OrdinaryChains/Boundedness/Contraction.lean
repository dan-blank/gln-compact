import ArtinConjecture.AllFields.Complexes.OrdinaryChains.Basic
noncomputable section
open scoped Classical TensorProduct
namespace ArtinAllFields.Cx.Bd
open Ch
variable {R₀ R M : Type} [CommRing R₀] [IsArtinianRing R₀] [AddCommGroup M] [Module R₀ M] [DifferentialGrading M] {B : ℤ}

theorem exists_contraction [Module.Projective R₀ M] (dg : IsDifferentialGraded R₀ M)
    (ex : ∀ n > B, ∀ x : M, x ∈ DifferentialGrading.X n → d x ∈ (Ring.jacobson R₀ • ⊤ : Submodule R₀ M) → ∃ y, x - d y ∈ (Ring.jacobson R₀ • ⊤ : Submodule R₀ M)) :
    ∃ h : Module.End R₀ M, Deg 1 h ∧ ∀ n > B, ∀ x ∈ DifferentialGrading.X n, x = d (h x) + h (d x) := by
  obtain ⟨D, hD⟩ : ∃ D : Module.End R₀ M, ∀ x, D x = d x := ⟨⟨⟨d, map_add _⟩, dg.d_smul⟩, fun _ => rfl⟩
  have ss := (Module.isTorsionBySet_quotient_ideal_smul M (Ring.jacobson R₀)).isSemisimpleModule_iff.1 inferInstance
  obtain ⟨m, nil⟩ := IsSemiprimaryRing.isNilpotent (R := R₀)
  generalize Ring.jacobson R₀ = J at *
  have st (f : Module.End R₀ M) {x} (h : x ∈ (J • ⊤ : Submodule R₀ M)) : f x ∈ (J • ⊤ : Submodule R₀ M) := Submodule.smul_top_le_comap_smul_top J f h
  obtain ⟨G, deg, hG⟩ : ∃ G : Module.End R₀ M, Deg 1 G ∧ ∀ x, d x - d (G (d x)) ∈ (J • ⊤ : Submodule R₀ M) := by
    let q := (J • ⊤ : Submodule R₀ M).mkQ
    obtain ⟨π, hπ⟩ := IsSemisimpleModule.extension_property (LinearMap.range (q ∘ₗ D)).subtype Subtype.val_injective .id
    obtain ⟨g, hg⟩ := Module.projective_lifting_property (q ∘ₗ D).rangeRestrict (π ∘ₗ q) (LinearMap.surjective_rangeRestrict _)
    obtain ⟨G, hG⟩ := dg.exists_glue fun n => dg.part (n + 1) ∘ₗ g
    refine ⟨G, fun n x m => hG n x m ▸ dg.part_mem _ _, dg.induct (fun n x m => ?_) fun _ _ u v => by
      simpa only [map_add, add_sub_add_comm] using add_mem u v⟩
    have : q (D (g (D x))) = q (D x) := congrArg Subtype.val ((LinearMap.congr_fun hg (D x)).trans (LinearMap.congr_fun hπ ⟨q (D x), x, rfl⟩))
    simpa [hG _ _ (dg.d_mem m), hD, dg.d_part, dg.part_self (dg.d_mem m)] using st (dg.part (n - 1)) ((Submodule.Quotient.eq _).1 this.symm)
  obtain ⟨h, hh⟩ : ∃ h : Module.End R₀ M, ∀ x, h x = G (x - G (d x)) := ⟨G * (1 - G * D), by simp [hD]⟩
  obtain ⟨ν, hν⟩ : ∃ ν : Module.End R₀ M, ∀ x, ν x = x - d (h x) - h (d x) := ⟨1 - D * h - h * D, by simp [hD]⟩
  have dz {n} {x : M} (m : x ∈ DifferentialGrading.X n) : x - G (d x) ∈ DifferentialGrading.X n := sub_mem m (by simpa using deg (dg.d_mem m))
  have dh : Deg 1 h := fun n x m => hh x ▸ deg (dz m)
  have dν {n} {x : M} (m : x ∈ DifferentialGrading.X n) (k : ℕ) : (ν ^ k) x ∈ DifferentialGrading.X n := by
    induction k with
    | zero => exact m
    | succ k m => rw [pow_succ', Module.End.mul_apply, hν]; exact sub_mem (sub_mem m (by simpa using dg.d_mem (dh m))) (by simpa using dh (dg.d_mem m))
  have small (n) (lt : n > B) (x : M) (m : x ∈ DifferentialGrading.X n) : ν x ∈ (J • ⊤ : Submodule R₀ M) := by
    obtain ⟨y, hy⟩ := ex n lt _ (dz m) (by rw [map_sub]; exact hG x)
    convert add_mem (st (1 - D * G) hy) (hG y) using 1
    simp [hν, hh, hD, dg.dd]; abel
  refine ⟨∑ k ∈ .range m, h * ν ^ k, fun n x m => by rw [LinearMap.sum_apply]; exact sum_mem fun k _ => dh (dν m k), fun n lt x mx => ?_⟩
  have (k : ℕ) : (ν ^ k) x ∈ (J ^ k • ⊤ : Submodule R₀ M) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ' ν, Module.End.mul_apply, ← dg.part_self (dν mx k), pow_succ, mul_smul]
      exact Submodule.smul_induction_on ih (fun r hr y _ => by rw [map_smul, map_smul]; exact Submodule.smul_mem_smul hr (small n lt _ (dg.part_mem _ _)))
        fun _ _ u v => by rw [map_add, map_add]; exact add_mem u v
  have z : (ν ^ m) x = 0 := by simpa [nil] using this m
  rw [LinearMap.sum_apply, LinearMap.sum_apply, map_sum, ← Finset.sum_add_distrib]
  refine ((Finset.sum_range_sub' (fun k => (ν ^ k) x) m).trans (by simp [z])).symm.trans (Finset.sum_congr rfl fun k _ => ?_)
  have c := LinearMap.congr_fun (Commute.pow_left (a := ν) (b := D) (LinearMap.ext fun x => by simp [hν, hD, dg.dd]) k).eq x
  simp only [Module.End.mul_apply, hD] at c
  simp only [pow_succ', Module.End.mul_apply, hν, c]; abel

end ArtinAllFields.Cx.Bd
