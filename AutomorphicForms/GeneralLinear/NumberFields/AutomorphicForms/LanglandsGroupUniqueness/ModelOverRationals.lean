import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.ModelOverNumberField
import GaussianModel.FiniteCovers.MainTheoremPart03
import GaussianModel.Foundations.Motives.Reductions.Tower

open Filter Topology Matrix Function NumberField IsDedekindDomain
open GaussianFoundations.Motives (GalQ Qbar)
open ModelCorollaries.Statement (Rep)
open GaussianFoundations LanglandsGroupTheory

noncomputable section
namespace GeneralLinearForms.Unique.UniquenessHypothesesOverRat
open UniquenessHypothesesOverField

theorem kr_mem_nhds_one {d : ℕ} (ρ : Rep GalQ d) : (componentMapKernel ρ : Set GalQ) ∈ 𝓝 1 := by
  obtain ⟨V, v, h⟩ := GaussianFoundations.Motives.Local.noSmall_unitary (ι := Fin d)
  obtain ⟨U, s, o, m⟩ := mem_nhds_iff.1 ((map_continuous ρ).continuousAt.preimage_mem_nhds (by rwa [map_one]) : ρ ⁻¹' V ∈ 𝓝 1)
  obtain ⟨H, l⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o m
  have := h (H.toSubgroup.map ρ.toMonoidHom) (by rintro _ ⟨x, a, rfl⟩; exact s (l a))
  exact mem_of_superset H.toOpenSubgroup.mem_nhds_one ((Subgroup.map_eq_bot_iff _).1 this)

end GeneralLinearForms.Unique.UniquenessHypothesesOverRat
