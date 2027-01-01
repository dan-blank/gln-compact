import Functoriality.Statements.AutomorphicForms.BaseChangeCuspidality.GaloisConjugate
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.PotentialAutomorphy.Preliminaries
import AutomorphicForms.GeneralLinear.InducedSystems.Main
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GoodFieldLocal.HeckeCharacters
-- The kernel's hypothesis `chr`: characters of `E` induced to a Galois `F` are represented, although gln induces representations to ℚ only.
-- Way round: induce to ℚ, restrict to `F`; by stages and Mackey this contains the induction to `F`; take its cuspidal parts and add them up.
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace RankTwoByInduction
open NumberField IsDedekindDomain Filter RamanujanSelberg TransferCuspidality
open scoped Classical Pointwise

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem induced_of_rational (kit : CuspidalityInputs) (gal : IsGalois ℚ F) (c1 : C1 F E)
    {R : ∀ (K : Type) [Field K] [NumberField K], GeneralLinearForms.SatakeSystemBackground.Sys K → Prop} (P : GeneralLinearForms.Descent.Pre R)
    (part : ∀ d a : Fam F, R F a → IsCuspidalConstituent d a → R F d)
    {b : Fam E} (hb : IsCuspidalFamily b) (r : R E b) : R F (automorphicInductionSatake F b) := by
  have D := kit.dec F
  have L := kit.l0 F
  have B := kit.l1 ℚ F
  have G := kit.l2 ℚ F
  have autβ := BaseChangeInductionAdjunction.automorphic_induction_of_cuspidal kit c1 b hb
  have rδ : R F (bc F (automorphicInductionSatake ℚ b)) := P.restrict F _ (P.induce E b r)
  have stages : automorphicInductionSatake ℚ (automorphicInductionSatake F b) = automorphicInductionSatake ℚ b :=
    (GeneralLinearForms.InducedSystems.towerTransitivity_holds ℚ F E).2.2 b
  rw [← stages] at rδ
  choose c hc using fun σ : Gal(F/ℚ) => G.ex σ (automorphicInductionSatake F b)
  have my := G.mackey gal _ c hc
  have rest : Aut (∑ σ ∈ Finset.univ.erase 1, c σ) := (BaseChangeInductionAdjunction.automorphic_sum_and_iprod_sum kit _ _ c autβ
    fun σ => BaseChangeInductionAdjunction.conjAut kit σ _ _ (hc σ) autβ).1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 1)] at my
  obtain ⟨l, hl, e⟩ := D.list _ autβ
  have sumA : ∀ l : List (Fam F), (∀ d ∈ l, IsCuspidalFamily d) → Aut l.sum := by
    intro l
    induction l with
    | nil => exact fun _ => D.zero
    | cons d l ih =>
        intro h
        rw [List.sum_cons]; exact D.add _ _ (D.ofCusp d (h d (by simp))) (ih fun x hx => h x (by simp [hx]))
  have each : ∀ d ∈ l, R F d := fun d hd => part d _ rδ ⟨hl d hd, (l.erase d).sum + ∑ σ ∈ Finset.univ.erase 1, c σ,
    D.add _ _ (sumA _ fun x hx => hl x (List.mem_of_mem_erase hx)) rest, by
      refine L.trans _ _ _ my ?_
      rw [← add_assoc, ← List.sum_cons, ← (List.perm_cons_erase hd).sum_eq]
      exact L.addI _ _ _ _ (L.trans _ _ _ (L.symm _ _ ((G.one _ _).1 (hc 1))) e) (L.refl _)⟩
  refine P.congr F _ _ (?_ : R F l.sum) (L.symm _ _ e)
  rw [← Fin.sum_univ_getElem l]
  exact P.sum F _ _ fun i => each _ (List.getElem_mem i.2)

/-- `chr` as `represented_of_higher` asks for it, with "represented" as in `Descent.core`. What is left: `part`, which the kernel needs anyway, and the characters of `E` themselves. -/
theorem chr_of_part (kit : CuspidalityInputs) (gal : IsGalois ℚ F) (c1 : C1 F E)
    {L : GaussianFoundations.Lin} [GaussianFoundations.World L] [GaussianFoundations.Integers.Large L] (Θ : GaussianFoundations.Integers.Theta L) (h : LanglandsGroupTheory.Equipped L)
    (part : ∀ d a : Fam F, LanglandsGroupTheory.Represents Θ a → IsCuspidalConstituent d a → LanglandsGroupTheory.Represents Θ d)
    (one : ∀ c : Pl E → ℂ, IsUnitaryHeckeCharacter₂ c → LanglandsGroupTheory.Represents Θ (sing c)) :
    ∀ c : Pl E → ℂ, IsUnitaryHeckeCharacter₂ c → LanglandsGroupTheory.Represents Θ (automorphicInductionSatake F (sing c)) := fun c hc =>
  induced_of_rational kit gal c1 (GeneralLinearForms.Descent.s_pre L Θ h) part hc (one c hc)


/-- A unitary Hecke character is represented. -/
theorem represented_character {L : GaussianFoundations.Lin} [GaussianFoundations.World L] [GaussianFoundations.Integers.Large L] (Θ : GaussianFoundations.Integers.Theta L)
    (h : LanglandsGroupTheory.Equipped L) {c : Pl E → ℂ} (hc : IsUnitaryHeckeCharacter₂ c) : LanglandsGroupTheory.Represents Θ (sing c) := by
  obtain ⟨f, hf⟩ := hc
  obtain ⟨χ, hχ⟩ := GeneralLinearForms.GoodFieldModel.Hecke.central f
  refine (GeneralLinearForms.Descent.s_pre L Θ h).congr E _ _ (h.character Θ ⟨χ, rfl⟩) ?_
  filter_upwards [hf] with v s
  have := hχ v _ s
  simp only [Multiset.prod_singleton] at this
  exact congrArg (fun z : ℂ => ({z} : Multiset ℂ)) this

/-- The kernel's `chr`, from `part` alone. -/
theorem chr_holds (kit : CuspidalityInputs) (gal : IsGalois ℚ F) (c1 : C1 F E)
    {L : GaussianFoundations.Lin} [GaussianFoundations.World L] [GaussianFoundations.Integers.Large L] (Θ : GaussianFoundations.Integers.Theta L) (h : LanglandsGroupTheory.Equipped L)
    (part : ∀ d a : Fam F, LanglandsGroupTheory.Represents Θ a → IsCuspidalConstituent d a → LanglandsGroupTheory.Represents Θ d) :
    ∀ c : Pl E → ℂ, IsUnitaryHeckeCharacter₂ c → LanglandsGroupTheory.Represents Θ (automorphicInductionSatake F (sing c)) :=
  chr_of_part kit gal c1 Θ h part fun _ => represented_character Θ h

end RankTwoByInduction
