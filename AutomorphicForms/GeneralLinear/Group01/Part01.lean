import AutomorphicForms.GeneralLinear.CharacterExtension.Statement
import AutomorphicForms.GeneralLinear.SeparatingHeckeCharacters.ConjugatePlaces

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Rq
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions

open GeneralLinearForms.AdelicAnalysis
section
variable {k : Type} [Field k] [NumberField k]
def ordv (v : Pl k) (x : v.adicCompletion k) : ℤ := -WithZero.log (Valued.v x)
def One (S : Finset (Pl k)) (M : (Ad k)ˣ) (ξ : k) : Prop := ξ ≠ 0 ∧ IsSquare (mixedEmbedding k ξ) ∧
  ∀ v ∈ S, ‖algebraMap k (v.adicCompletion k) ξ - 1‖ ≤ ‖pv v M.val‖
def Big (D a L : (Ad k)ˣ) : Prop := ∀ v, ‖pv v D.val‖ ≤ ‖pv v (4 * a.val * L.val ^ 2)‖
def Gf [AdeleTopologyProperties k] (a L : (Ad k)ˣ) : ℂ :=
  ∫ x in {x | IsIntegralAdele₂ ((L⁻¹).val * x) ∧ ‖pinf x‖ ≤ 1}, psi ((a.val - infiniteInclusion (pinf a.val)) * x ^ 2) ∂muA k
def ru (ξ : kˣ) : (Ad k)ˣ := Units.map (algebraMap k (Ad k)).toMonoidHom ξ
end
def Group01Def1 : Prop := ∀ (k : Type) [Field k] [NumberField k] (S : Finset (Pl k)) (M : (Ad k)ˣ) (e : Pl k → ℂ), (∀ v ∉ S, ‖e v‖ = 1) →
  (∀ v ∈ S, ‖pv v M.val‖ < 1) → (∀ ξ, One S M ξ → ∏ᶠ v ∉ S, e v ^ ordv v (algebraMap k _ ξ) = 1) → satakeSystemTheory.Cusp S (ch e)
def St_g3 : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (S : Finset (Pl k)) (α : 𝓞 k) (D a b L : (Ad k)ˣ), IsDif D → Big D a L → (∀ v ∉ S, 2 * α ∉ v.asIdeal) →
  (∀ v ∈ S, pv v b.val = pv v a.val) → (∀ v ∉ S, pv v b.val = algebraMap k _ (α : k) * pv v a.val) →
  Gf b L = (∏ᶠ v ∉ S, leg α v ^ ordv v (pv v (a * D⁻¹).val)) * Gf a L
def St_leg : Prop := ∀ (k : Type) [Field k] [NumberField k] (α : 𝓞 k) (S : Finset (Pl k)), (∀ v ∉ S, 2 * α ∉ v.asIdeal) → satakeSystemTheory.Cusp S (ch (leg α))
def St_dir : Prop := ∀ (k : Type) [Field k] [NumberField k] (m : ℕ) (χ : DirichletCharacter ℂ m) (S : Finset (Pl k)), m ≠ 0 →
  (∀ v ∉ S, (m : 𝓞 k) ∉ v.asIdeal) → satakeSystemTheory.Cusp S (ch fun v => χ (Ideal.absNorm v.asIdeal))
def St_sig : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] (σ : Gal(K/k))
  (S S' : Finset (Pl K)) (a : Sys K), (∀ w ∉ S', Hk.gal σ w ∉ S) → satakeSystemTheory.Cusp S a → satakeSystemTheory.Cusp S' fun w => a (Hk.gal σ w)

end GeneralLinearForms.Rq
