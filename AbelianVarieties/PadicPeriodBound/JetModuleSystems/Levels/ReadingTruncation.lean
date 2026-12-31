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
def IsX (d : ℕ) (e : Option (Fin n)) (i : ℕ) (y : c.K.S.X (one c.b)) : Prop := y ∈ c.HeightIndexedElementSet (fun j => c.D j / c.D₁ j) _ ∧ ∀ᶠ v in c.most,
  c.red v y = (c.pl v).cell₃ _ (c.μ 0) (c.qi v d) (fun _ : Unit => e) i
def xp (d : ℕ) (e : Option (Fin n)) (i : ℕ) := @epsilon _ ⟨0⟩ (c.IsX d e i)
def Std : Prop := (∀ d : Fin n → ℕ, (∀ p, d p ≤ 2 * k) → c.IsH d (c.h₀ d)) ∧ ∀ d ≤ 2 * k, ∀ e i, c.IsX d e i (c.xp d e i)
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
def Tie.Off {d} (t : c.Tie d) : Prop := ∀ s, ∀ I > 0, HCone.nrm (c.K.off _ 0 I (t.u s)) ^ 2 + n * (2 * k) * (1 - c.δ) ≤ HCone.nrm (c.hD d) ^ 2
def Tie.Cut {d} (t : c.Tie d) : Prop := ∀ y, y = up _ _ _ (c.ys 1) → 0 ≤ ip y (t.u 1) ∧ dist (c.K.sh _ 0 1 (y ⊞₂ t.u 1)) (y ⊞₂ t.u 1) ^ 2 ≤ 24 * n * k * c.δ
def kC (S : Sight c.b c.F) {M : ExponentialSizeIndexSets c.b} (a : MonomialBoxLevel c.b c.V) (h : ∀ j, c.G j → M.ι j → c.FirstLevelIndexType j) : (c.g.lk S).Y (c.AmbientAtLevel M a) → (c.g.lk S).Y (c.AmbientAtLevel M a) :=
  (c.g.lk S).act (ι := c.AmbientAtLevel M a) (κ := c.AmbientAtLevel M a) fun j _ => mx ℂ fun y => (((y.1.1.1, y.1.1.2 * h j y.1.1.1 y.1.2), y.1.2), y.2)
variable (c)
abbrev J₁ {M : ExponentialSizeIndexSets c.b} := c.jj (M := M) (M' := M) c.a₁ (fun j g _ => c.fl j g) 1
def SightCondition (et r : ℕ → ℕ) (S : Sight c.b c.F) : Prop := (∀ j y, S.σ j y = c.σ j) ∧ ∀ᶠ j in c.UU, et j ≤ S.et j ∧ S.r j ≤ r j
abbrev Sg₁ := c.SightCondition (c.ρ ^ 2 * c.D₁) (c.ρ ^ 3 * c.D₁)
structure Jet : Prop where
  tame : ∀ M S r, c.SightCondition (c.ρ ^ 2 * c.D₁) r S → Sight.Tame (S := S) (fun j _ => c.J₁ (M := M) j) ∧ Sight.Bd (S := S) fun j _ => c.J₁ (M := M) j
  jet : ∀ S s i, c.Sg₁ S → c.see S c.J₁ (c.hat c.a₁ s i) = (c.g.lk S).red (c.K.cn _ (c.K.cell₃ _ (c.μ s) 1 some i))
  sp : ∀ M S (Γ : ∀ j, c.FirstLevelIndexType j → Prop) (y : c.K.X M c.a₁) (h : ∀ j, c.G j → c.FirstLevelIndexType j), c.SightCondition (c.ρ ^ 2 * c.D₁) c.Q S → (∀ j, Γ j 1) → c.K.St _ Γ y → (∀ j g, Γ j (h j g)) →
    kC S _ (fun j g _ => h j g) (c.see S (c.jj (M' := M) _ 1 1) y) = c.see S (c.jj (M' := M) _ 1 1) y
end Cx

def All (p : ∀ {m n k l : ℕ} {Δ : Fam m n k} {A : Arith} {T : Δ.Tower l} {x : UniversalCover₂ Δ.x}, Cx A T x → Prop) : Prop :=
  ∀ (m n k l : ℕ) (Δ : Fam m n k) (A : Arith) (T : Δ.Tower l) (dg : Degree A) 𝒮 𝒮₁, ∀ᶠ C : ℕ in atTop, ∀ (x : UniversalCover₂ Δ.x) (c : Cx A T x),
    c.g.dg = dg → c.𝒮 = 𝒮 → c.𝒮₁ = 𝒮₁ → c.C = C → p c
structure Cx.ContextProperties (c : Cx A T x) : Prop where
  cov : c.Cov
  reg : c.Reg
  carrierLaws₂ : c.CarrierLaws
  cols : c.Cols
  hats : c.HatLadderFrobenius
  std : c.Std
def RegisterStatement : Prop := All fun c => c.Reg
def DeepLevelStatement : Prop := All fun c => c.ContextProperties → c.TwoLevelCondition → ∀ᶠ v in c.most, Cx.Deep v
def JetProperty : Prop := All fun c => c.ContextProperties → c.Jet
def JoinProperty : Prop := ∀ (m n k l : ℕ) (Δ : Fam m n k) (T : Δ.Tower l), 0 < k → l.Prime → Δ.Crys → T.Wit → ∃ (A : Arith) (dg : Degree A) (𝒮 : _) (𝒮₁ : _),
  ∀ᶠ C : ℕ in atTop, ∀ x B (U : Ultrafilter ℕ) (Q : ℕ → ℕ), 8 * (3 ^ (2 * k + 5) * C) ≤ B → ↑U ≤ (atTop : Filter ℕ) → Tendsto Q atTop atTop →
    ∃ c : Cx A T x, c.g.dg = dg ∧ c.𝒮 = 𝒮 ∧ c.𝒮₁ = 𝒮₁ ∧ c.C = C ∧ c.E = 3 ^ (2 * k + 5) * C ∧ c.B = B ∧ c.b.U = U ∧ c.Q = Q
def WitnessStatement : Prop := JoinProperty → All (fun c => c.ContextProperties) → SpanningWitnessOf

end JetModuleSystems.S
