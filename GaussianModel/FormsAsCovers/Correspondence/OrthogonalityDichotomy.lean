import GaussianModel.FormsAsCovers.Correspondence.Defs
import GaussianModel.FormsAsCovers.Correspondence.RankinSelberg
import GaussianModel.FormsAsCovers.Correspondence.GraphAverage
import GaussianModel.FormsAsCovers.Correspondence.Irreducible
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.AdelicGroup
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Smooth
import GaussianModel.RankTwo.Automorphic.FourthMoment.Resolution.InfinityTypes
import GaussianModel.FormsAsCovers.Correspondence.ConverseTheorem.ConverseHypotheses
import GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Haar
import GaussianModel.FormsAsCovers.Correspondence.ConverseTheorem.WeilGroup

noncomputable section
namespace FormsAsCovers.Close
open Filter Topology ComplexConjugate Automorphic Automorphic.Primes
open GaussianFoundations (Lin World Flow)
open GaussianFoundations.Ideles (DegOne)
open LanglandsGroupTheory (Represents Equipped)
open AutomorphicGLn.Statement (Forms IsImaginaryQuadratic)
variable {k : Type} [Field k] [NumberField k] {L : Lin} [World L] [GaussianFoundations.Integers.Large L] {Θ : GaussianFoundations.Integers.Theta L} {α : Place k → Multiset ℂ}
  {F : Forms k} {σ : F.Form}

theorem Tempered.bounded (h : Tempered α) {d : ℕ} (card : ∀ᶠ v in cofinite, (α v).card = d) : ∃ C, ∀ v, ‖(α v).sum‖ ≤ C :=
  (IsBoundedUnder.bddAbove_range_of_cofinite (f := fun v => ‖(α v).sum‖) ⟨d, eventually_map.2 <| (h.and card).mono fun v h => by
    simpa [h.2] using norm_powerSum_le (fun z m => (h.1 z m).le) 1⟩).imp fun _ h v => h ⟨v, rfl⟩

theorem tempered_of_represents (h : Represents Θ α) : Tempered α ∧ ∃ C, ∀ v, ‖(α v).sum‖ ≤ C := by
  obtain ⟨Z, N, Λ, h⟩ := h
  obtain ⟨e, s, h⟩ := LanglandsGroupTheory.Forms.represents_iff.1 h
  obtain ⟨d, card⟩ := s.card
  have t : Tempered α := (Λ.eventually_exists.and h).mono fun v ⟨⟨u, f⟩, e⟩ _ => e u f ▸ s.norm_eq
  exact ⟨t, t.bounded ((Λ.eventually_exists.and h).mono fun v ⟨⟨u, f⟩, e⟩ => e u f ▸ card u)⟩

omit [GaussianFoundations.Integers.Large L] in
theorem represents_map_mul_osc (h : Represents Θ α) (t : ℝ) : Represents Θ fun v => (α v).map (· * osc t v) := by
  obtain ⟨Z, N, Λ, h⟩ := h
  obtain ⟨e, s, h⟩ := LanglandsGroupTheory.Forms.represents_iff.1 h
  exact ⟨Z, N, Λ, LanglandsGroupTheory.Forms.represents_iff.2 ⟨_, s.twist ((LanglandsGroupTheory.Forms.isChar_exp Z t).comp Λ.group.subtype continuous_subtype_val),
    h.mono fun v e u f => by simp only [e u f, Function.comp, Subgroup.coe_subtype, f.pos, osc_eq_exp_log_pnorm_mul_I, Complex.ofReal_mul]⟩⟩

theorem Persists.congr {b c : Place k → ℝ} (e : b =ᶠ[cofinite] c) : Persists b → Persists c := fun ⟨y, m, ne, t⟩ => ⟨y, m, ne, fun u cont compact => by
  have e := window_congr (g := fun v : DegOne k => b v) (h := fun v => c v) compact ((Subtype.val_injective.tendsto_cofinite.eventually e).mono fun _ => congrArg _)
  exact (t cont compact).congr' (e.add (e.comp_tendsto (tendsto_atTop_add_const_right _ y tendsto_id)))⟩

variable [IsImaginaryQuadratic k] (h : Equipped L) (K : F.SatisfiesClassicalTheorems) (t : Tempered (F.α σ))
include h K t

end FormsAsCovers.Close
