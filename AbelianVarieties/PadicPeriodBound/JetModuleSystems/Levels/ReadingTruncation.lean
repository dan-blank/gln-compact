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
def OnG (j : ℕ) (g : Ren) : Prop := ∀ ω a, (∀ y, a ≠ nm (c.sideLength j y) (c.nl j (.inr (.inr y)))) → g.1 ω a = ω a
def add (j : ℕ) (f : NameSampleSpace → Fin n → c.ContextPolynomials) : Ren := (epsilon fun g : Ren => c.OnG j g ∧ ∀ ω y,
  (c.sideLength j y : ℤ) ∣ c.gc j y (g.1 ω) - c.gc j y ω - (f ω y.1).coeff (Finsupp.equivFunOnFinite.symm fun u => (y.2 u : ℕ)))⁻¹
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
def IsA : Option c.V → Prop := fun u => ∃ y, u = some (.inr y)
abbrev aX (a : MonomialBoxLevel c.b c.V) := a.only fun u => ¬c.IsA u
abbrev aA (a : MonomialBoxLevel c.b c.V) := (a.only c.IsA).ix
def evA (a : MonomialBoxLevel c.b c.V) (w : ∀ j, Option c.V → c.K.L j) : LaurentMatrixFamily c.V c.K.K (c.aA a) (c.aA a) := fun j s e => ∏ u, (w j u + (s u : ℕ)) ^ (e u : ℕ)
def Ξ (a : MonomialBoxLevel c.b c.V) (w : ∀ j, Option c.V → c.K.L j) (y : c.K.X (one c.b) a) : c.K.X (c.aA a) (c.aX a) :=
  c.K.tm _ (c.evA a w) (c.K.S.op (ι := c.AmbientAtLevel (one c.b) a) (κ := c.AmbientAtLevel (c.aA a) (c.aX a)) (fun _ z y => if z.1.1 = y.1.1 ∧ ∀ u, (y.2 u : ℕ) = z.1.2 u + z.2 u then 1 else 0) y)
def Own (γ : Fin c.Γ) (w : ∀ j, Option c.V → c.K.L j) : Prop := ∀ᶠ j in c.UU, ∃ y : c.K.L j, 0 < y.order ∧
  (c.S γ).Ψ.eval₂ ((cst _ _).comp (c.K.f j)) y = ((c.S γ).M : c.K.L j) * xv _ _ none ∧ ∀ u, w j (some (.inr (.inr (γ, u)))) =
    MumfordTateTateForms.AS.cen c.B (c.κ j) (c.ll γ) (c.L γ) y (cst _ _ (c.K.f j ⟨0, 1⟩)) (c.β γ : c.K.L j)⁻¹
      ((c.S γ).D.eval₂ ((cst _ _).comp (c.K.f j)) fun i => xv _ _ (some (.inl i)))⁻¹ (fun i => xv _ _ (some (.inl i))) u
def Far (γ : Fin c.Γ) (w : ∀ j, Option c.V → c.K.L j) : Prop := ∀ᶠ j in c.UU, ∀ u, (∀ y, u ≠ .inr (γ, y)) →
  ∃ P : MvPolynomial (Option (Fin m)) (c.F.L j), P.totalDegree ≤ c.κ j ∧ w j (some (.inr u)) = P.eval₂ (cst _ _) fun i => xv _ _ (i.map .inl)
def fs (j : ℕ) (γ : Fin c.Γ) (s : Option c.V → ℕ) (p : Fin n) : c.ContextPolynomials := MvPolynomial.aeval
  (Sum.elim (fun u : Option (Fin m) => (.X (u.map .inl) : c.ContextPolynomials)) fun u => MvPolynomial.X (some (.inr (.inr (γ, u)))) - (s (some (.inr (.inr (γ, u)))) : c.ContextPolynomials)) (c.fh j γ p)
structure Tie (d : Fin n → ℕ) where
  u₀ : c.TruncationAuxType
  u : Fin 4 → c.TruncationAuxType
  u_eq : ∀ s, u s = c.hat _ s 0 ⊞₂ u₀
  mem : u₀ ∈ c.HeightIndexedElementSet c.D _
  st : c.K.St _ (c.kp 0) u₀
  nrm : nrm u₀ = nrm (c.hD d) ∧ ∀ s, ip (c.hat _ s 0) u₀ = 0 ∧ nrm (u s) ^ 2 ≤ ip (u s) (c.K.DistinguishedAmbientElement _ _ 0 ⊞₂ c.hD d)
  ren : ∀ g : ℕ → Ren, (∀ j, (∀ e, c.Z j e ∘ (g j).1 = c.Z j e) ∧ c.nG j ∘ (g j).1 = c.nG j ∧ ∀ h, Commute (c.π j h) (g j)) → c.K.S.ren g u₀ = u₀
  seed : ∀ γ ξ w, ∀ e > 0, ∀ z, c.Own γ w → c.Far γ w → LaurentMatrixAdmissible (c.aX (c.aD 1 e)) (c.evA (c.aD 1 e) w) → z = c.Ξ (c.aD 1 e) w (up _ _ _ u₀) →
    c.K.seed _ 0 ξ (tw c.K.S (ν := c.aA (c.aD 1 e)) (fun _ y => y.1.2) (fun j s => c.add j fun ω p => c.ξ j (ξ.1, ix _ ξ.2) ω • c.fs j γ (s ·) p) z) = z
  track : ∀ y i, i ≠ 0 → c.K.St _ (c.kp i) y → (∀ g : ℕ → Ren, (∀ j, c.OnG j (g j) ∧ (∀ e, c.Z j e ∘ (g j).1 = c.Z j e) ∧ ∀ h, Commute (c.π j h) (g j)) → c.K.S.ren g y = y) → ip (c.K.DistinguishedAmbientElement _ _ 0 ⊞₂ c.hD d) y ≤ ip u₀ y
  onto : (∀ p, d p = 2 * k) → ∀ s, (∀ I > 0, HCone.nrm (c.K.off _ 0 I (u s)) ^ 2 + n * (2 * k) * (1 - c.δ) ≤ HCone.nrm (c.hD d) ^ 2) → ∀ᶠ v in c.most, Onto v s
  cut : (∀ p, d p = 2 * k - Δ.h p) → ∀ᶠ v in c.most, Onto v 1 → (c.pl v).sh _ 0 1 (lf v (u 1) ⊞₂ OO v 1) = lf v (u 1) ⊞₂ OO v 1
variable {c}
def Tie.Cut {d} (t : c.Tie d) : Prop := ∀ y, y = up _ _ _ (c.ys 1) → 0 ≤ ip y (t.u 1) ∧ dist (c.K.sh _ 0 1 (y ⊞₂ t.u 1)) (y ⊞₂ t.u 1) ^ 2 ≤ 24 * n * k * c.δ
variable (c)
end Cx

end JetModuleSystems.S
