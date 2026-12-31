import AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.Reciprocity.Statement
import AutomorphicForms.GeneralLinear.NumberFields.Statements.Statement.EveryNumberField
import Results.Clauses.AbelianVarieties.Statements.Statement
import Results.Clauses.AbelianVarieties.Assembly.AbstractForms
import Results.Clauses.IntegralRepresentations.Burnside

set_option autoImplicit false

noncomputable section
namespace MainClauses.AbelianCuspForms
open NumberField Filter

variable {K : Type} [Field K] [NumberField K]

theorem isWeil_iff (α : System K) (a : ℕ) : IsWeil α a ↔ FiniteCoverTheory.Statement.IsWeil α a := Iff.rfl
theorem isCompatible_iff (α : System K) (d a : ℕ) : IsCompatible α d a ↔ FiniteCoverTheory.Statement.IsCompatible α d a := Iff.rfl
theorem ofWeight_one_iff (l : Multiset ℂ) : GeneralLinearForms.LanglandsGroupStatements.OfWeight 1 l ↔ ∀ z ∈ l, z = 1 / 2 ∨ z = -1 / 2 :=
  forall₂_congr fun z _ => weight_one_iff z

def isobaricSum {r : ℕ} (π : Fin r → WeightForm K) : RamanujanSelberg.RealIsobaricSum K := ⟨r, fun i => (π i).f, fun _ => 0⟩

theorem isobaricSum_sat {r : ℕ} (π : Fin r → WeightForm K) : ∀ᶠ v in cofinite, (isobaricSum π).HasIsobaricSatakeParameters v (∑ i, (π i).α v) :=
  (eventually_all.2 fun i => (π i).sat).mono fun v hv =>
    ⟨fun i => (π i).α v, hv, (sum_map_mul_zero (RamanujanSelberg.q v) (fun _ => 0) (fun _ => rfl) fun i => (π i).α v).symm⟩

theorem sum_algebraic {r : ℕ} (π : Fin r → WeightForm K) : GeneralLinearForms.Reciprocity.Algebraic (fun v => ∑ i, (π i).α v) (∑ i, (π i).f.n) 1 := by
  refine ⟨isobaricSum π, fun _ => rfl, rfl, isobaricSum_sat π, fun τ => ⟨∑ i, (π i).l τ,
    ⟨fun i => (π i).l τ, fun i => ((π i).inf τ).1, (sum_map_add_zero (fun _ => 0) (fun _ => rfl) fun i => (π i).l τ).symm⟩,
    (ofWeight_one_iff _).2 fun z hz => ?_⟩⟩
  obtain ⟨i, -, hi⟩ := Multiset.mem_sum.1 hz
  exact ((π i).inf τ).2 z hi

theorem algebraic_split {β : System K} {m : ℕ} (h : GeneralLinearForms.Reciprocity.Algebraic β m 1) :
    ∃ (r : ℕ) (π : Fin r → WeightForm K), ∀ᶠ v in cofinite, β v = ∑ i, (π i).α v := by
  obtain ⟨Y, hU, -, hS, hI⟩ := h
  obtain ⟨a, l, ha, hl, hβ⟩ := choose_terms RamanujanSelberg.q Y.x hU (fun v i => RamanujanSelberg.Sat v (Y.f i).φ) (fun τ i => RamanujanSelberg.HasInfinitesimalCharacter τ (Y.f i).φ) (fun z => z = 1 / 2 ∨ z = -1 / 2) β hS
    fun τ => (hI τ).imp fun l h => ⟨h.1, (ofWeight_one_iff l).1 h.2⟩
  exact ⟨Y.r, fun i => ⟨Y.f i, a i, l i, ha i, hl i⟩, hβ⟩

theorem forms_free (hA : GeneralLinearForms.Reciprocity.AlmostEverywhere) (r r' : ℕ) (π : Fin r → WeightForm K) (π' : Fin r' → WeightForm K)
    (h : ∀ᶠ v in cofinite, ∑ i, (π i).α v = ∑ i, (π' i).α v) : r = r' := by
  obtain ⟨⟨j⟩, hB⟩ := (hA K).2 2
  obtain ⟨e, -⟩ := (hB j).members (isobaricSum π) (isobaricSum π') (fun v => ∑ i, (π i).α v) <|
    ((isobaricSum_sat π).and ((isobaricSum_sat π').and h)).mono fun v hv => ⟨hv.1, (congrArg ((isobaricSum π').HasIsobaricSatakeParameters v) hv.2.2).mpr hv.2.1⟩
  exact Fin.equiv_iff_eq.1 ⟨e⟩

theorem forms (hA : GeneralLinearForms.Reciprocity.AlmostEverywhere) : Forms (fun π : WeightForm K => π.α) fun π => π.f.n where
  pos π := π.f.pos
  card π := π.sat.mono fun _ h => h.1
  weight := weight_of_sums fun _ π =>
    have h := ((hA K).1.compatible _ _ _).1 (sum_algebraic π)
    ⟨(isWeil_iff _ _).2 h.1, (isCompatible_iff _ _ _).2 h.2⟩
  split β m hw hc := algebraic_split (((hA K).1.compatible β m 1).2 ⟨(isWeil_iff _ _).1 hw, (isCompatible_iff _ _ _).1 hc⟩)
  free := forms_free hA

theorem join (hC : Core) (hA : GeneralLinearForms.Reciprocity.AlmostEverywhere) : CorrespondenceFiniteAllNumberFields := fun K _ _ =>
  have c := hC K
  have f := (forms (K := K) hA).clauses c
  { equivalence := c.equivalence, bijection := f.bijection, index := c.index, compatible := c.compatible, rank := f.rank,
    traces := fun P π h => c.traces P π.α h, centre := c.centre, dimension := f.dimension, dual := fun P π π' h h' => c.dual P π.α π'.α h h' }

end MainClauses.AbelianCuspForms
