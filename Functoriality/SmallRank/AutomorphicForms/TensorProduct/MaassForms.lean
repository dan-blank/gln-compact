import Functoriality.SmallRank.AutomorphicForms.TensorProduct.EnlargingTypes
open NumberField IsDedekindDomain Filter Matrix
open scoped Classical
noncomputable section
namespace AutomorphicTensorProduct
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
variable {k : Fld} [NumberField k]
theorem sph_ev (I : In) (A : Isob k) : ∀ᶠ v in cofinite, SphI A v := by
  induction A using Multiset.induction_on with
  | empty => exact .of_forall fun v π m => by simp at m
  | cons π A ih =>
    rcases isEmpty_or_nonempty (Pl k) with e | ⟨⟨v⟩⟩
    · exact .of_forall fun v => e.elim v
    filter_upwards [ih, (I.glob k _ π.f v π.2).2.2.2.2.2.2.2.2.2.2.2.2] with v a b ρ m
    rcases Multiset.mem_cons.1 m with rfl | m
    exacts [b, a ρ m]
theorem isobaric_spherical_singleton_iff {π : CF k} {v} : SphI {π} v ↔ (π.f.loc v).Sph := by simp [SphI]
theorem support_singleton_eq_local_support (π : CF k) (v) : isobaricSupport {π} v = supp (localComponentClass π.f v) := by simp [isobaricSupport]
theorem isobaric_satake_singleton (π : CF k) (v) : satI {π} v = sat (π.f.loc v) := by simp [satI]
variable [IsCMField k]
theorem split_conj_place {v : Pl k} (h : Split v) : Split (cv v) := by unfold Split at *; rw [conjPlace_conjPlace₂]; exact h.symm
def hull (U : Finset (Pl k)) : Finset (Pl k) := U ∪ U.image cv
theorem mem_hull {U : Finset (Pl k)} {v} : v ∈ hull U ↔ v ∈ U ∨ cv v ∈ U := by
  simp only [hull, Finset.mem_union, Finset.mem_image]
  exact or_congr_right ⟨fun ⟨w, a, b⟩ => by rw [← b, conjPlace_conjPlace₂]; exact a, fun h => ⟨_, h, conjPlace_conjPlace₂ v⟩⟩
theorem cst_hull (U : Finset (Pl k)) : CSt (hull U) := fun v h => by rw [mem_hull] at h ⊢; rw [conjPlace_conjPlace₂]; exact h.symm
theorem split_hull {U : Finset (Pl k)} (h : ∀ v ∈ U, Split v) : ∀ v ∈ hull U, Split v := fun v m =>
  (mem_hull.1 m).elim (h v) fun m => conjPlace_conjPlace₂ v ▸ split_conj_place (h _ m)
end AutomorphicTensorProduct
