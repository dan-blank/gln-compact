import Functoriality.SmallRank.AutomorphicForms.WeilRepresentation.FinitePlace
import Functoriality.SmallRank.Adeles.AdelicGroups.ProductFormula
import Functoriality.SmallRank.AutomorphicForms.CellEstimates.SUnitCharacters
import Functoriality.SmallRank.Statements.SymplecticTransfer.SectionStatements
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace SymplecticTransfer.GlobalWeilRepresentation
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
theorem ae_T {ι : Type} {p : ι → Prop} (h : ∀ᶠ v in cofinite, p v) : ∃ T : Finset ι, ∀ v ∉ T, p v :=
  ⟨(Filter.eventually_cofinite.1 h).toFinset, fun v hv => by simpa using hv⟩
theorem ae_unit {x : F} (hx : x ≠ 0) : ∀ᶠ v : Pf F S0 in cofinite, ‖toV v.1 x‖ = 1 :=
  eventually_norm_finiteAdeleEval_unit_eq_one (Units.map (toFiniteAdelesAway F S0).toMonoidHom (Units.mk0 x hx))
end SymplecticTransfer.GlobalWeilRepresentation
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace SymplecticTransfer.GlobalWeilRepresentation
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
  {ψ : GlobalAddCharacter F S0} (M : Mps ψ n)
theorem ae_good (ψ : GlobalAddCharacter F S0) : ∀ᶠ v in cofinite, OddUnram v.1 (ψ.loc v) := by
  filter_upwards [ψ.unram, ae_unit (S0 := S0) (two_ne_zero (α := F))] with v h1 h2
  exact ⟨by rwa [map_ofNat] at h2, h1⟩
theorem fp_ind (p : ℂ → Prop) (h1 : p 1) (hm : ∀ a b, p a → p b → p (a * b)) {ι : Type} {f : ι → ℂ}
    (h : ∀ i, p (f i)) : p (∏ᶠ i, f i) := finprod_induction p h1 hm h
variable {M}
theorem fp_mul {ι : Type} {f g : ι → ℂ} (hf : ∀ᶠ i in cofinite, f i = 1) (hg : ∀ᶠ i in cofinite, g i = 1) :
    ∏ᶠ i, f i * g i = (∏ᶠ i, f i) * ∏ᶠ i, g i := finprod_mul_distrib hf hg
end SymplecticTransfer.GlobalWeilRepresentation
end
end
