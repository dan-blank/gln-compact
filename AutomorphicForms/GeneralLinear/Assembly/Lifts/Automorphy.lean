import AutomorphicForms.GeneralLinear.Assembly.Lifts.Exactness
import AutomorphicForms.GeneralLinear.Assembly.Lifts.Descent

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix

namespace GeneralLinearForms.LanglandsGroupStatements.FunctorialLifts₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Main.Top

theorem comp {H X : Type} [Group H] [TopologicalSpace H] {l : Filter X} {Fr : X → H → Prop} {s m : ℕ} {n : Fin s → ℕ} (r : Param (UnitaryGroupProduct n) m) (u : X → UnitaryGroupProduct n)
    (h : ∀ i, ∃ ρ : Param H (n i), ∀ᶠ v in l, ∀ g, Fr v g → (ρ g).val.charpoly.roots = (u v i).val.charpoly.roots) :
    ∃ ρ : Param H m, ∀ᶠ v in l, ∀ g, Fr v g → (ρ g).val.charpoly.roots = (r (u v)).val.charpoly.roots := by
  choose ρ h using h
  exact ⟨r.comp ⟨⟨⟨fun g i => ρ i g, funext fun i => map_one _⟩, fun a b => funext fun i => map_mul _ a b⟩, continuous_pi fun i => (ρ i).continuous⟩,
    (eventually_all.2 h).mono fun v hv g hg => lift_roots r fun i => hv i g hg⟩

theorem exists_par_cus_charpoly_roots {k : Type} [Field k] [NumberField k] {s : ℕ} {f : Fin s → Form k} {u : Pl k → UnitaryGroupProduct fun i => (f i).n} (hu : ∀ᶠ v in cofinite, SatAt f v (u v)) (i : Fin s) :
    ∃ S, Par (f i) S (fun v => (u v i).val.charpoly.roots) ∧ IsUnimodularCuspidalOff S fun v => (u v i).val.charpoly.roots :=
  exists_par_cus_of_eventually_sat (hu.mono fun _ h => ⟨h i, s_uni _ _⟩)

theorem autK (F : Frame3) (K : Type) [Field K] [NumberField K] (mt : ∀ S c, IsUnimodularCuspidalOff S c → F.RepK K c) (ds : ∀ α, F.RepK K α → IsWeaklyAutomorphic α) : Aut K := by
  intro s f m r u hu
  obtain ⟨ρ, hρ⟩ := comp (l := cofinite) (Fr := (F.level K).IsFrob) r u fun i => by
    obtain ⟨S, -, h⟩ := exists_par_cus_charpoly_roots hu i
    obtain ⟨d, ρ, hρ⟩ := (F.level K).absolute _ (mt S _ h)
    have := (numberFieldPlaces_residueCard_holds K).2.1
    obtain ⟨v, ⟨g, hg⟩, e⟩ := ((F.level K).ex.and hρ).exists
    obtain rfl : d = (f i).n := by rw [← uni_card (ρ g), e g hg, uni_card]
    exact ⟨ρ, hρ⟩
  exact ds _ (F.repK K _ m ρ hρ)

end GeneralLinearForms.LanglandsGroupStatements.FunctorialLifts₂
