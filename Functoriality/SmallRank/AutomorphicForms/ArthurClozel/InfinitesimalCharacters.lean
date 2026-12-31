import Functoriality.SmallRank.AutomorphicForms.LocalBaseChange.IteratedInduction
import Functoriality.SmallRank.RealGroups.LanglandsClassification.SmoothIwasawa
import Functoriality.SmallRank.RealGroups.LanglandsClassification.ComplexStandardModules
import Functoriality.SmallRank.AutomorphicForms.LocalBaseChange.Statement
import Functoriality.SmallRank.AutomorphicForms.LocalBaseChange.UnitaryInduction
import Functoriality.SmallRank.RealGroups.LanglandsClassification.Twisting
open NumberField Matrix Filter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
noncomputable section
namespace AutomorphicRepresentationsGL.ArchimedeanBaseChange
open CharactersWithLocalConditions AutomorphyLiftingStatement BadulescuRenardClassification Loc ShintaniLocalBaseChange
variable {n : ℕ}
def WW (β : SymplecticTransfer.Blocks n) (φ : Fin β.r → SymmetricPowerDeduction.RI × ℝ) (e : Fin β.r → Bool) (a : Fin n) : ℤ × ℂ :=
  match φ (β.blk a) with
  | (.inl c, x) => (0, x + c.2 * Complex.I)
  | (.inr c, x) => (if (∃ b, a < b ∧ β.blk b = β.blk a) ↔ e (β.blk a) = true then ((c.1 : ℕ) : ℤ)
      else -((c.1 : ℕ) : ℤ), x + c.2 * Complex.I)
theorem sg (I : Type) [Fintype I] {Λ : Type} (f : I → Λ) : Finset.univ.val.map f = ∑ i, {f i} :=
  (Multiset.bind_singleton _ _).symm
theorem map_WW_eq_resRC {β : SymplecticTransfer.Blocks n} {a : Fin β.r → SymmetricPowerDeduction.RI × ℝ} (e) (a0 : ∀ i, Fintype.card (β.B i) = (a i).1.dim) :
    Finset.univ.val.map (WW β a e) = restrictRealParameterToComplex (Finset.univ.val.map a) := by
  rw [sg, sg, res_sum, ← Fintype.sum_fiberwise β.blk]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := a0 i
  rcases q : a i with ⟨c | c, y⟩ <;> rw [q] at this
  · rw [Finset.sum_congr rfl (g := fun _ => {(0, y + c.2 * Complex.I)}) fun x _ => by simp only [WW, x.2, q],
      Finset.sum_const, Finset.card_univ, this]; simp [SymmetricPowerDeduction.RI.dim, restrictRealParameterToComplex]
  · obtain ⟨x, y, h1, h2⟩ := two this
    rw [Fintype.sum_eq_add x y (fun z => h1.ne (congrArg _ z)) fun z hz => absurd (h2 z) (not_or.2 hz)]
    have hx : ∃ b, x.1 < b ∧ β.blk b = i := ⟨y, h1, y.2⟩
    have hy : ¬ ∃ b, y.1 < b ∧ β.blk b = i := by
      rintro ⟨b, b1, b2⟩
      rcases h2 ⟨b, b2⟩ with rfl | rfl
      exacts [lt_asymm h1 b1, lt_irrefl _ b1]
    simp only [WW, x.2, y.2, q, hx, hy, restrictRealParameterToComplex, Multiset.singleton_bind]
    cases e i
    · simpa using Multiset.pair_comm _ _
    · simp
theorem inf_std {β : SymplecticTransfer.Blocks n} {a : Fin β.r → SymmetricPowerDeduction.RI × ℝ} (ε) (a0 : ∀ i, Fintype.card (β.B i) = (a i).1.dim) :
    Inf tR (realStandardModule β a ε) (pz (restrictRealParameterToComplex (Finset.univ.val.map a))) := by
  rw [← map_WW_eq_resRC (fun _ => true) a0, pz, Multiset.map_map]
  have := inf_R (fun i => (LocalHarmonicAnalysis.Lr.G.InducingCharacterData β a ε i).1) fun i => (LocalHarmonicAnalysis.Lr.G.InducingCharacterData β a ε i).2
  simp only [← LocalHarmonicAnalysis.Lr.G.realInducingCharacter_eq_realCharacter] at this
  have := this.mono (V := realStandardModule β a ε) (Submodule.span_le.2 fun _ h => h.1)
  rw [show ((fun a : ℤ × ℂ => a.2 + (a.1 : ℂ) / 2) ∘ WW β a fun _ => true) = fun i => (LocalHarmonicAnalysis.Lr.G.InducingCharacterData β a ε i).2 from ?_]
  · exact this
  funext i; simp only [WW, LocalHarmonicAnalysis.Lr.G.InducingCharacterData, Function.comp]
  rcases a (β.blk i) with ⟨c | c, x⟩
  · simp
  · dsimp only; split_ifs <;> simp_all <;> ring
theorem inf_parR {M : Submodule ℂ (GL (Fin n) ℝ → ℂ)} (i : IsIrreducibleAdmissibleLieKModule M) {φ} (h : HasRealParameter (MonoidHom.id _) M φ) :
    Inf tR M (pz (restrictRealParameterToComplex φ)) := by
  obtain ⟨β, a, ε, p, -, rfl, m⟩ := h
  exact (inf_std ε p).maps (realStandardModule_eq_span β a ε ▸ isLieKModule_span_standard) i m
theorem infinitesimalCharacter_of_hasComplexParameter {M : Submodule ℂ (GL (Fin n) ℂ → ℂ)} (i : IsIrreducibleAdmissibleLieKModule M) {φ} (h : HasComplexParameter (MonoidHom.id _) M φ) :
    Inf tP M (pz φ) ∧ Inf tQ M (antiholomorphicExponents φ) := by
  obtain ⟨a, -, rfl, m⟩ := h
  rw [span_principalSeriesKFinite] at m
  exact ⟨(inf_C a).1.maps (span_principalSeriesKFinite (𝕜 := ℂ) _ ▸ isGK_span_prin) i m, (inf_C a).2.maps (span_principalSeriesKFinite (𝕜 := ℂ) _ ▸ isGK_span_prin) i m⟩
theorem holomorphicExponents_neg (φ) : pz (ng φ) = antiholomorphicExponents φ := by simp [pz, antiholomorphicExponents, sub_eq_add_neg, neg_div]
theorem antiholomorphicExponents_restrict (φ) : antiholomorphicExponents (restrictRealParameterToComplex φ) = pz (restrictRealParameterToComplex φ) := by rw [← holomorphicExponents_neg, conjParameter_restrictRealToComplex]
theorem abs_re_lt_half_of_restrictReal {φ} (h : ∀ a ∈ φ, |a.2| < 1 / 2) : ∀ a ∈ restrictRealParameterToComplex φ, |a.2.re| < 1 / 2 := fun a ha => by
  obtain ⟨⟨c | c, x⟩, hb, ha⟩ := Multiset.mem_bind.1 ha
  · rw [Multiset.mem_singleton.1 ha]; simpa using h _ hb
  · simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha
    rcases ha with rfl | rfl <;> simpa using h _ hb
variable {K : Type} [Field K] [NumberField K] (I : T.LocInf) (MS : BoundTowardsRamanujanArchimedean)
include I MS
omit MS
include MS
variable {K' : Type} [Field K'] [NumberField K'] {π : Cusp K (Fin n)} {Q : IC K' n} (hn : 0 < n) (u : π.Unitary)
include hn u
end AutomorphicRepresentationsGL.ArchimedeanBaseChange
