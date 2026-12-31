import AbelianVarieties.PadicPeriodBound.JetModuleSystems.Levels.TwoLevels

open Filter Topology Matrix Fintype NumberField Metric
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.S
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical MumfordTateTateForms.AH
open JetTheory (NameSampleSpace Ren coord iv nm FZ)
open MumfordTateTateForms.V (UniversalCover₂)
open MumfordTateTateForms.N (mx)
open MumfordTateTateForms.AS (Ser Aux CentreVariables cv hd)
open PeriodBoundJetGap (Fld)
local notation "ℤi" => GaussianInt
variable {m n k l : ℕ} {Δ : Fam m n k} {A : Arith} {T : Δ.Tower l} {x : UniversalCover₂ Δ.x}
namespace Cx
variable (c : Cx A T x)
abbrev ContextPolynomials := MvPolynomial (Option c.V) ℤ
abbrev LevelAuxIndex (j : ℕ) := Fin n × (Option c.V → Fin (c.κ j ^ c.C + 1))
def sideLength (j : ℕ) (y : c.LevelAuxIndex j) : ℕ := side (c.Q j) (c.κ j) (card (Option c.V)) c.C (∑ u, y.2 u)
def gc (j : ℕ) (y : c.LevelAuxIndex j) : NameSampleSpace → ℤ := iv (coord (c.sideLength j y) (c.nl j (.inr (.inr y))))
def nG (j : ℕ) (ω : NameSampleSpace) (p : Fin n) : c.ContextPolynomials := ∑ α, .monomial (Finsupp.equivFunOnFinite.symm fun u => (α u : ℕ)) (c.gc j (p, α) ω)
def tay (G : NameSampleSpace → Fin n → c.ContextPolynomials) (s : Option c.V → ℕ) (y : Fin n × (Option c.V → Fin (2 * k))) (ω : NameSampleSpace) : ℤ :=
  MvPolynomial.eval (fun u => (s u : ℤ)) (hd (Finsupp.equivFunOnFinite.symm fun u => (y.2 u : ℕ)) (G ω y.1))
abbrev O (a : MonomialBoxLevel c.b c.V) := amb (one c.b) a
def IsH (d : Fin n → ℕ) (y : c.K.S.X (c.O (c.aD 1 1))) : Prop := y ∈ c.HeightIndexedElementSet c.D _ ∧ IsModularAtLevel _ _ y ∧ ∀ᶠ v in c.most,
  (c.pl v).S.op (ι := c.O (c.aD 1 1)) (κ := c.O (c.aD 1 1)) (fun j s e => ∏ u, ((s.2 u : ℕ) : (v j).k) ^ (e.2 u : ℕ)) (c.red v y) =
    (c.pl v).S.par (ι := c.O (c.aD 1 1)) fun j s => zq v j (fun y => d y.1 - ∑ u, (y.2 u : ℕ)) (c.tay (c.nG j) fun u => s.2 u)
def h₀ (d : Fin n → ℕ) := @epsilon _ ⟨0⟩ (c.IsH d)
abbrev TruncationAuxType := c.K.X (one c.b) (c.aD 1 1)
def hD (d : Fin n → ℕ) : c.TruncationAuxType := c.K.ind _ (c.h₀ d)
def qi (v : Win c.F) (d j : ℕ) : c.Zn j := Ring.inverse (pw v d j : c.Zn j)
def IsY (i : ℕ) (y : c.K.X (one c.b) c.a₁) : Prop := y ∈ c.HeightIndexedElementSet (fun j => c.D j / c.D₁ j) _ ∧ c.K.St _ (c.kp i) y ∧ ∀ᶠ v in c.most,
  c.red v y = (c.pl v).kk _ (c.un' fun j => frm 1 (c.qi v (2 * k) j • 1)) (c.red v (c.hat c.a₁ 0 i))
def ys (i : ℕ) := @epsilon _ ⟨0⟩ (c.IsY i)
variable {c}
variable (c)
end Cx

end JetModuleSystems.S
