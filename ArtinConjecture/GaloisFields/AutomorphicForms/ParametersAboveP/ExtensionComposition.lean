import Reciprocity.RegularWeight.PadicGroups.LocalLanglands.Statement
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
namespace ArtinGaloisProofs.DescentAtP
open LocalCorrespondence (lf WD)

theorem exists_small {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) :
    ∃ t : v.adicCompletion F, t ≠ 0 ∧ ‖t‖ < 1 := by
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
  refine ⟨FinitePlace.embedding v (algebraMap (𝓞 F) F z), ?_, (FinitePlace.norm_lt_one_iff_mem F v z).2 hz⟩
  exact (map_ne_zero _).2 ((map_ne_zero_iff _ (IsFractionRing.injective (𝓞 F) F)).2 hz0)

@[instance_reducible]
def nontriviallyNormedFieldStructure {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) :
    NontriviallyNormedField (v.adicCompletion F) :=
  NontriviallyNormedField.ofNormNeOne (by
    obtain ⟨t, h0, h1⟩ := exists_small v
    exact ⟨t, h0, h1.ne⟩)

section inv
variable {x y z : LocalCorrespondence.LF}

theorem ext_surj (e : LocalCorrespondence.Ext x y) (h : e.deg = 1) : Function.Surjective e.f := by
  let _ := e.f.toAlgebra
  intro c
  obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero' (1 : y.K) one_ne_zero).1 h c
  exact ⟨a, by rwa [Algebra.smul_def, mul_one] at ha⟩

theorem deg_of_surj (e : LocalCorrespondence.Ext x y) (h : Function.Surjective e.f) : e.deg = 1 := by
  let _ := e.f.toAlgebra
  show Module.finrank x.K y.K = 1
  refine (finrank_eq_one_iff_of_nonzero' (1 : y.K) one_ne_zero).2 fun c => ?_
  obtain ⟨a, rfl⟩ := h c
  exact ⟨a, by rw [Algebra.smul_def, mul_one]; rfl⟩

end inv
end ArtinGaloisProofs.DescentAtP
