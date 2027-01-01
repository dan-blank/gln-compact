import AutomorphicForms.GeneralLinear.ArchimedeanModels.BumpOperatorLinearity
import AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.SpectralTheory.HeckeStability

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology BoundedContinuousFunction

noncomputable section
namespace GeneralLinearForms.Proofs₂.AdmissibilityEigenspaces
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels GeneralLinearForms.AdelicAnalysis
open GeneralLinearForms.Proofs₂.SmoothVectorInvariantSpace (Lin lin_all lin_and lin_eq lin_congr e av cont_uni)

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem sym_prod {V ι : Type} [AddCommGroup V] [Module ℂ V] (b : V → V → ℂ) (B : ι → Module.End ℂ V)
    (hs : ∀ i x y, b (B i x) y = b x (B i y)) (hc : ∀ i j, Commute (B i) (B j)) (l : List ι) :
    ∀ x y, b ((l.map B).prod x) y = b x ((l.map B).prod y) := by
  induction l with
  | nil => intro x y; simp
  | cons i l ih =>
    intro x y
    have hcm : Commute (B i) (l.map B).prod := Commute.list_prod_right _ _ fun z hz => by
      obtain ⟨j, _, rfl⟩ := List.mem_map.1 hz
      exact hc i j
    rw [List.map_cons, List.prod_cons]
    conv_rhs => rw [hcm.eq]
    simp only [Module.End.mul_apply]
    rw [hs, ih]

section
variable [TrivialFieldCondition k] [AdeleTopologyProperties k] {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] {μ : Measure 𝕜} {ι : Type} [Fintype ι]
  {A : UniformInfinitePlaces k 𝕜 ι} {M : (Ad k)ˣ} {u : ℝ}

theorem exB (hA : BumpOperatorPreservesCuspidalSpace) (hN : BumpOperatorLinear) (hμ : μ.IsAddHaarMeasure) (hn : 0 < n) (V : Submodule ℂ (AdelicBoundedContinuous k n))
    (hV : ∀ φ, φ ∈ V ↔ IsCuspidalWithRealCentralCharacter M u φ) (i : ι) (β : Mx n 𝕜 → ℝ) (hβ : IsSymmetricBumpKernel β) :
    ∃ B : Module.End ℂ V, ∀ φ : V, ⇑(B φ).1 = cJ μ A i (fun x => (β x.val : ℂ)) φ.1 := by
  have ex : ∀ φ : V, ∃ ψ : V, ⇑ψ.1 = cJ μ A i (fun x => (β x.val : ℂ)) φ.1 := fun φ => by
    obtain ⟨ψ, e1, e2⟩ := hA k 𝕜 μ ι A n M u i β hμ hn hβ φ.1 ((hV _).1 φ.2)
    exact ⟨⟨ψ, (hV _).2 e1⟩, e2⟩
  choose Af hAf using ex
  have key : ∀ (c : ℂ) (x y : V), Af (c • x + y) = c • Af x + Af y := fun c x y =>
    Subtype.ext (DFunLike.coe_injective (by
      rw [hAf]
      have := hN k 𝕜 μ ι A n i β hμ hβ c x.1 y.1
      show cJ μ A i (fun x => (β x.val : ℂ)) ((c • x.1 + y.1 : AdelicBoundedContinuous k n) : G k n → ℂ) = c • ⇑(Af x).1 + ⇑(Af y).1
      rw [this, hAf, hAf]))
  have z : Af 0 = 0 := by
    have := key (-1) 0 0
    simpa using this
  refine ⟨{ toFun := Af, map_add' := fun x y => by simpa using key 1 x y,
            map_smul' := fun c x => by simpa [z] using key c x 0 }, hAf⟩

end

end GeneralLinearForms.Proofs₂.AdmissibilityEigenspaces
