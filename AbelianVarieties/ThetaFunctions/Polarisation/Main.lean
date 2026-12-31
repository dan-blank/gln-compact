import AbelianVarieties.ThetaFunctions.AlgebraicTheta.Part01
import AbelianVarieties.ThetaFunctions.AlgebraicTheta.RiemannRelations
import AbelianVarieties.ThetaFunctions.Polarisation.Defs
import AbelianVarieties.ThetaFunctions.Exponential.EtaleChart
import AbelianVarieties.ThetaFunctions.ThetaSeries.TorsionValues

namespace TorusPolarisation.T

open CategoryTheory AlgebraicGeometry Matrix Five AnalyticThetaSeries.K ThetaAlgebraization Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : Fld} {e : Qb →+* ℂ} {B : AbVar M} {w : B.X ⟶ B.X}
  {j : V (Fin g) →+ ThetaGeometricPoints.AdditiveValuedPoints B (e.comp (algebraMap M Qb))} {σ : RingAut ℂ}

theorem mem_Ln_iff_exists_lat {x : V (Fin g)} : x ∈ StandardLattice₂ g ↔ ∃ l, x = lat l := by
  refine ⟨fun h => ?_, fun ⟨l, h⟩ => AddSubgroup.subset_closure ⟨l, h.symm⟩⟩
  induction h using AddSubgroup.closure_induction with
  | mem x h => exact h.imp fun _ => Eq.symm
  | zero => exact ⟨0, by ext <;> simp [lat]⟩
  | add x y _ _ a b =>
    obtain ⟨l, rfl⟩ := a
    obtain ⟨m, rfl⟩ := b
    exact ⟨l + m, by ext <;> simp [lat]⟩
  | neg x _ a =>
    obtain ⟨l, rfl⟩ := a
    exact ⟨-l, by ext <;> simp [lat]⟩

def ratToRealAddHom (g : ℕ) : RationalVectorPair (Fin g) →+ V (Fin g) := AddMonoidHom.mk' re fun a b => by ext <;> simp [re]

theorem nsmul_re_mem_Ln_iff {n : ℕ} {a : RationalVectorPair (Fin g)} : n • re a ∈ StandardLattice₂ g ↔ n • a ∈ IntegralVectors₂ _ := by
  rw [WAll.re_lat, ← mem_Ln_iff_exists_lat]
  exact iff_of_eq (congrArg _ (map_nsmul (ratToRealAddHom g) n a).symm)

theorem re_mem_realLattice_iff {a : RationalVectorPair (Fin g)} : re a ∈ StandardLattice₂ g ↔ a ∈ IntegralVectors₂ _ := by simpa using nsmul_re_mem_Ln_iff (n := 1)

theorem exists_re_eq_of_nsmul_mem_standardLattice {n : ℕ} (hn : n ≠ 0) {x : V (Fin g)} (h : n • x ∈ StandardLattice₂ g) : ∃ a, re a = x := by
  obtain ⟨l, hl⟩ := mem_Ln_iff_exists_lat.1 h
  exact WAll.re_rat ⟨n, l, hn, by rw [Nat.cast_smul_eq_nsmul, hl]⟩

theorem exists_rat_restriction_of_mapsTo_lattice {U : V (Fin g) →ₗ[ℝ] V (Fin g)} (h : ∀ l ∈ StandardLattice₂ g, U l ∈ StandardLattice₂ g) :
    ∃ U' : RationalVectorPair (Fin g) →ₗ[ℚ] RationalVectorPair (Fin g), (∀ a, re (U' a) = U (re a)) ∧ ∀ l ∈ IntegralVectors₂ _, U' l ∈ IntegralVectors₂ _ := by
  choose f hf using fun a : RationalVectorPair (Fin g) => show ∃ b, ratToRealAddHom g b = U (ratToRealAddHom g a) by
    obtain ⟨m, m0, hm⟩ := WAll.exists_den a
    exact exists_re_eq_of_nsmul_mem_standardLattice m0 (map_nsmul U m _ ▸ h _ (nsmul_re_mem_Ln_iff.2 hm))
  refine ⟨(AddMonoidHom.mk' f fun a b => WAll.re_inj (show ratToRealAddHom g _ = ratToRealAddHom g _ by
    simp only [map_add, hf])).toRatLinearMap, hf, fun l hl => re_mem_realLattice_iff.1 ?_⟩
  exact (congrArg (· ∈ StandardLattice₂ g) (hf l)).mpr (h _ (re_mem_realLattice_iff.2 hl))

end TorusPolarisation.T
