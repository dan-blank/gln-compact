import GaussianModel.FormsAsCovers.MainTheorem.Model.CoverTower.BandOrders
import GaussianModel.FormsAsCovers.MainTheorem.Fibres.FarTests.TowerTest

noncomputable section
namespace FormsAsCovers.Cover
open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Places GaussianFoundations.Graphs GaussianFoundations.Crossings FormsAsCovers.Period FormsAsCovers.Close LanglandsGroupTheory Filter Topology MeasureTheory Set
open GaussianFoundations.Ideles (Place DegOne)
open Grand (thetaCode HasField Fld legField)

theorem exists_fibre_outside {L L' : Lin} [World L] [Grand.Arith L] [World L'] [Sheaves L'] [Places L'] {Z Y : GaussianFoundations.Flow} {N : Integers.Cover (thetaCode L) Z}
    {M : Integers.Cover (thetaCode L) Y} {n : ℕ} [HasField n] [Subsingleton (NumberField.InfinitePlace (Fld n))] {Λ : LanglandsGroupTheory.Labels N (Fld n)} {Γ : LanglandsGroupTheory.Labels M (Fld n)}
    {q : flow Λ →ₜ* flow Γ} (h : Fast.IsOrdinary Λ (Fast.ordinary L n)) (res : Fast.IsRestriction q) (le : legField L n ≤ M.field) (R : Realisation M L')
    (S : Finset (Place (Fld n))) : ∃ J, (boxes R Γ).prime J ∉ S := by
  let Good (𝔭 : Place (Fld n)) (w : flow Λ) := Fast.incl Λ w ∈ Fast.periods N (Fast.ordinary L n 𝔭)
  have many : ∀ᶠ 𝔭 in cofinite, (∃ u, Λ.IsFrob 𝔭 (flowEquiv Λ u) ∧ Good 𝔭 u) ∧
      ∀ U : Subgroup (flow Λ), (∀ w, (flow Λ).pos w = 0 → Good 𝔭 w → w ∈ U) → Hermite.Unramified 𝔭 U := by
    refine Maass.Legs.eventually_primesAbove.1 ?_
    filter_upwards [h.factors.exists_selects ((LanglandsGroupTheory.likely_hasLength N).and h.isTrue)] with p k 𝔭 m
    obtain ⟨v, k, s, l, t⟩ := k 𝔭 m _ ((withDensity_absolutelyContinuous _ _ (ae_iff.1 (Fast.ae_periods N (Fast.ordinary L n 𝔭)))).trans_le bot_le)
    obtain ⟨θ, a, pos⟩ := l.mem
    obtain ⟨u, e, fr⟩ := t 𝔭 s θ a pos
    replace a := e ▸ pow_mem a (primeDegree 𝔭)
    exact ⟨⟨u, fr, not_not.1 k s.pos a⟩, fun U k' => ⟨p, _, _, .place N v, m, l, ⟨u, a, fr⟩, fun w a z => k' w z (not_not.1 k s.pos a)⟩⟩
  replace many := many.and h.rational
  have per {𝔭 w θ} (r : Fast.IsRational Λ (Fast.ordinary L n 𝔭)) (g : Good 𝔭 w) : IsConj (q w) θ → (boxes R Γ).IsPeriod 𝔭 θ :=
    Eqns.isPeriod_of_mem R le h.factors (r.restrict res) fun U n => by
      obtain ⟨f, res, e⟩ := res
      exact (g _ (f.continuous.tendsto _ (e w ▸ n))).mono fun _ => .imp_right fun ⟨u, a, b⟩ => ⟨f u, res.periods a, b⟩
  have : Infinite (Place (Fld n)) := ⟨fun _ => by
    obtain ⟨p, e, k⟩ := (h.factors.sum_logb.and (Maass.Legs.eventually_primesAbove.2 (show ∀ᶠ _ : Place (Fld n) in cofinite, False by simp))).exists
    exact Module.finrank_pos.ne' (Nat.cast_eq_zero.1 (e.symm.trans (Finset.sum_eq_zero fun _ m => (k _ m).elim)))⟩
  obtain ⟨𝔭, ⟨⟨⟨_, -, g⟩, -⟩, r⟩, out⟩ := (many.and S.eventually_cofinite_notMem).exists
  obtain ⟨l, _, p, -⟩ := per r g (.refl _)
  obtain ⟨J, rfl⟩ := p.exists
  exact ⟨J, out⟩

end FormsAsCovers.Cover

namespace FormsAsCovers.Summit.LieCover
open GaussianFoundations GaussianFoundations.Integers Grand FormsAsCovers.Graph FormsAsCovers.Period FormsAsCovers.Close Filter NumberField

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] {𝓖 : Grand.Setting L n}
  {𝓗 : Grand.Setting L (Graph.base n)} {Z : GaussianFoundations.Flow} {W : Integers.Cover (thetaCode L) Z} {Λ : LanglandsGroupTheory.Labels W (Fld n)} {Fr : Ideles.DegOne (Fld n) → flow Λ}
  (abs : LanglandsGroupTheory.IsAbsolute W) (true : Λ.IsTrue (Fast.ordinary L n))

abbrev towerLevels {X : Total.Surface L n} {T : Total 𝓖 𝓗 X} {C : ℕ → LieCover Λ} {S} (A : ∀ j, (C j).TotalSpaceBandData Fr S T) (real : ∀ j, (C j).IsStraight)
    (nested : ∀ i, ∀ᶠ j in atTop, C i ≤ C j) (agree : ∀ i j, C i ≤ C j → ∀ p, Agree (C i) (C j) ((A i).bands.order p) ((A j).bands.order p)) :
    Fibres.TowerBands Fr S fun p => (T.place p).1 where
  C j := (A j).cover
  X j := (A j).bands
  legs j := by
    replace true := FormsAsCovers.Cover.isTrue_base true
    obtain ⟨J, out⟩ := FormsAsCovers.Cover.exists_fibre_outside (n := Graph.base n) (Fast.isOrdinary (n := Graph.base n) abs true) (C j).restricts
      (FormsAsCovers.Cover.group_eq_fixing (n := Graph.base n) abs true (C j).restricts).1 (A j).R S
    exact ((A j).bands.enough J ∅ out (by simp)).imp fun _ => And.left
  real := real
  lift {i θ} e := (nested i).mono fun j l => by
    obtain ⟨ρ, h⟩ := exists_descends l
    refine ⟨θ ∘ h.map, ⟨e.1.comp h.continuous_map, e.2.imp fun _ l y => h.pos_map y ▸ l _, fun l => e.3 ((h.pos_map _).trans_le l)⟩, funext fun w => congrArg θ (h.map_q w),
      fun t p _ => agree i j l p _ (e.shift t).2 (e.shift t).1 _ (funext fun w => congrArg θ ?_)⟩
    change h.map ((C j).q w * (GaussianFoundations.Flow.real _ t)⁻¹) = (C i).q w * (GaussianFoundations.Flow.real _ t)⁻¹
    simp only [← real i t, ← real j t, ← map_inv, ← map_mul, h.map_q]

end FormsAsCovers.Summit.LieCover
