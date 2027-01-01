import AutomorphicForms.GeneralLinear.NumberFields.Parts.Glue
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Examples.EigenformGL2
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GaussianField.GrowthDefs
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTate.IrreducibleCovers
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.PotentialAutomorphy.Main
import Reciprocity.AllWeights.AutomorphicForms.Transfers.Main
import AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.Assembly.Main
import GaussianModel.FiniteCovers.MainTheoremPart03
import GaussianModel.FiniteCovers.CuspForms.AllPrimes.Main
import GaussianModel.FiniteCovers.Assembly.CuspForms

/-! Cuspidal families over every number field are represented; rank two is the case the finite covers and the Artin representations use. -/
open NumberField Filter GaussianFoundations GaussianFoundations.Integers

namespace GeneralLinearForms.Descent
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Link

theorem core_holds : Core := MainTheorems₃.core ReciprocityAllWeights.transfers (UnramifiedPlaces.potential_second ReciprocityAllWeights.transfers)

variable {K : Type} [Field K] [NumberField K]

theorem isCover {n : ℕ} (hn : 1 ≤ n) (f : FormsOfAllRanks.Statement.Eigenform n K) : FormsAsCovers.Statement.IsCover f :=
  have w := (AdelicTransferComparison.toBoth ReciprocityAllWeights.transfers).2 ℚ K
  core_holds.coverK w.1 w.2 n hn f

variable {L : Lin} [World L] [Integers.Large L] (h : LanglandsGroupTheory.Equipped L) (Θ : Integers.Theta L)
include h

theorem represents {n : ℕ} (hn : 1 ≤ n) (f : FormsOfAllRanks.Statement.Eigenform n K) : LanglandsGroupTheory.Represents Θ (FormsAsCovers.Statement.params f) := by
  obtain ⟨Z, N, hA⟩ := (LanglandsGroupTheory.Main.theorem4 L Θ).2
  obtain ⟨⟨Λ⟩, k⟩ := isCover hn f L Θ Z N h hA
  obtain ⟨ρ, e, -⟩ := k Λ
  exact ⟨Z, N, Λ, n, ρ, e.mono fun _ x => x.2⟩

theorem cover (S) (τ : Sys K) (m : ℕ) (c : NoTransfers.IsCuspidalSystemOfRank S m τ) : LanglandsGroupTheory.Represents Θ τ := by
  obtain ⟨f, rfl, hf⟩ := c
  obtain ⟨E, e⟩ := (s_eig K).1 f S τ hf
  exact (represents h Θ f.pos (toReleaseK E)).congr (S.eventually_cofinite_notMem.mono e)
end GeneralLinearForms.Descent

namespace FiniteCoverTheory.Join
open LanglandsGroupTheory FiniteCoverTheory.Statement
variable {L : Lin} [World L] [Integers.Large L] {F : Type} [Field F] [NumberField F]

theorem represents_form (h : Equipped L) (Θ : Integers.Theta L) (f : RankTwoForms.Statement.Eigenform F) : Represents Θ (satake f) := by
  obtain ⟨c, s⟩ := GeneralLinearForms.Examples₂.s_one F f
  have fin : {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) | v.asIdeal ∣ f.level}.Finite := Ideal.finite_factors f.level_ne_bot
  exact GeneralLinearForms.Descent.cover h Θ fin.toFinset _ 2 ⟨⟨2, two_pos, f.φ, c⟩, rfl, fun v hv => s v fun d => hv (fin.mem_toFinset.2 d)⟩

variable [FiniteCoverConverse.HasInfinite]

theorem of_covers {f : RankTwoForms.Statement.Eigenform F} {a : ℕ} (h : Statement.IsAlgebraic f a) {P : Prop}
    (k : Always fun _ N ι => ∀ (Λ : Labels N F) (ρ : Unitary Λ.group 2), HasWeight ι ρ a → HasEigenvalues Λ ρ (satake f) → P) : P := by
  obtain ⟨L, _, _, ⟨Θ⟩, equipped⟩ := setting.world
  obtain ⟨Z, N, abs⟩ := setting.closure Θ
  obtain ⟨ι, i⟩ := setting.infinite N equipped
  obtain ⟨⟨Λ⟩, carries⟩ := (represents_form equipped Θ f).absolute abs
  obtain ⟨d, ρ, e⟩ := carries Λ
  obtain rfl : d = 2 := by
    obtain ⟨v, ⟨u, frob⟩, e⟩ := (Λ.eventually_exists.and e).exists
    simpa [satake, IsAlgClosed.card_roots_eq_natDegree] using congrArg Multiset.card (e u frob)
  exact k equipped abs i Λ ρ (Forms.algebraic_at_infinity Λ i (fun χ => ((represents_character equipped Θ χ).absolute abs).2 Λ) h ρ e) e

theorem artinRepresentations (k : Covers.NoLegs) (artin : Covers.Artin) : ArtinRepresentations := fun F _ _ _ h =>
  of_covers h fun _ _ _ _ _ _ _ h abs i Λ ρ w e => artin h abs i F Λ 2 ρ _ e (k h abs i _ _ ρ Λ.isOpen ((hasWeight_zero Λ.isOpen).1 w))

end FiniteCoverTheory.Join

namespace FiniteCoverTheory.Main
open Statement

theorem artin_representations : ArtinRepresentations := Join.artinRepresentations no_legs artin

theorem artin_at_every_prime : ArtinAtEveryPrime := Forms.AllPrimesCuspForms.artinAtEveryPrime artin_representations

end FiniteCoverTheory.Main

namespace GeneralLinearForms.Link.ST
open FiniteCoverTheory.Statement (satake)
variable {K : Type} [Field K] [NumberField K] {L : Lin} [World L] [Integers.Large L] {Θ : Integers.Theta L} {Z : Flow} {N : Integers.Cover Θ Z} (Λ : LanglandsGroupTheory.Labels N K)

theorem st_two (h : LanglandsGroupTheory.Equipped L) (a : LanglandsGroupTheory.IsAbsolute N) : St_two Λ := ⟨Two.exists_hecke Λ h, fun f => by
  obtain ⟨d, ρ, e⟩ := ((FiniteCoverTheory.Join.represents_form h Θ f).absolute a).2 Λ
  obtain rfl : d = 2 := by
    obtain ⟨v, ⟨u, frob⟩, e⟩ := (Λ.eventually_exists.and e).exists
    simpa [satake, IsAlgClosed.card_roots_eq_natDegree] using congrArg Multiset.card (e u frob)
  exact ⟨ρ, Two.irr Λ h (Λ.eventually_exists.and e), Λ.eventually_exists.and e⟩⟩

end GeneralLinearForms.Link.ST
