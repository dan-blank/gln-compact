import ArtinConjecture.GaloisFields.Statements.BaseChange.WeilRepresentations
import ArtinConjecture.GaloisFields.Statements.BaseChange.UnramifiedComparison
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_s3
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.InducedConverseTheorem ArtinGalois.FieldTowers
open DworkFamily.St (Fld)

section loc
open LocalCorrespondence (lf)

theorem deg_one {x y : LocalCorrespondence.LF} (e : LocalCorrespondence.Ext x y) (h : e.deg = 1) (u : y.K) : ∃ z : x.K, e.f z = u ∧ e.nm u = z := by
  let _ := e.f.toAlgebra
  have hb : (⊥ : Subalgebra x.K y.K) = ⊤ := Subalgebra.bot_eq_top_of_finrank_eq_one h
  have hu : u ∈ (⊥ : Subalgebra x.K y.K) := by rw [hb]; trivial
  obtain ⟨z, rfl⟩ := Algebra.mem_bot.1 hu
  refine ⟨z, rfl, ?_⟩
  show Algebra.norm x.K (algebraMap x.K y.K z) = z
  rw [Algebra.norm_algebraMap]
  have : Module.finrank x.K y.K = 1 := h
  rw [this, pow_one]

end loc

end ArtinGaloisProofs.e_s3
