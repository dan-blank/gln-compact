import AbelianVarieties.PadicPeriodBound.JetModuleSystems.Levels.CoverCarriers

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
open MumfordTateTateForms.AW (VI)
namespace Cx
variable (c : Cx A T x)
abbrev Tau (M : ExponentialSizeIndexSets c.b) := ∀ j (R : Type) [CommRing R], BlockAffineMaps n (c.J j) R → Matrix (M.ι j) (M.ι j) R
variable {c}
def tq (v : Win c.F) : c.Tau (CoverAuxiliaryType v) := fun j _ _ h => affM v j fun _ => h
section
variable {M : ExponentialSizeIndexSets c.b} (τ : c.Tau M) (a : MonomialBoxLevel c.b c.V)
abbrev Tau.Y (j : ℕ) (Y : Matrix (Fin n) (Fin n) ℂ) := τ j ℂ (frm 1 Y)
end
def Vw (v : Win c.F) (r : ℕ) (f : ℕ → Fin n → NameSampleSpace → ℤ) : c.K.S.X (CoverAuxiliaryType v) := run v 0 (2 * k) (c.row r) f
variable (c)
def φ (p : ℕ) : PolynomialFractionsAmbient m n := if h : c.Cr < p ∧ p.Prime then (c.crys p h.1 h.2).φ c.C else 1
variable {c} (v : Win c.F)
def φK (j : ℕ) : ℕ → Matrix (Fin n) (Fin n) (c.K.L j)
  | 0 => 1
  | r + 1 => φK j r * (c.φ (v j).p.1).map fun P => MvPolynomial.aeval (c.K.xL j · ^ pw v r j) P /
      MvPolynomial.aeval (c.K.xL j · ^ pw v r j) Δ.s ^ (c.Cr * (v j).p.1 * c.C)
abbrev lo (i : ℕ) := c.aD (pw v (2 * k - 1)) i
abbrev l₀ := c.lv (fun j => pw v (2 * k - 1) j * c.D j) (fun j => pw v (2 * k - 1) j * (c.τ j * c.D j)) 1
abbrev hi := c.aD (pw v (2 * k)) 1
abbrev DeepCarrierSpace (a : MonomialBoxLevel c.b c.V) := (c.pl v).X (CoverAuxiliaryType v) a
def tb (a : MonomialBoxLevel c.b c.V) (h : ∀ j, BlockAffineMaps n (c.J j) (Wt v j ((c.pl v).L j))) : DeepCarrierSpace v a → DeepCarrierSpace v a := (c.pl v).tm a fun j => tauM v j (h j)
def dp₀ (w : c.K.S.X (CoverAuxiliaryType v)) : DeepCarrierSpace v (l₀ v) :=
  c.red v (c.K.tm (M := CoverAuxiliaryType v) (M' := CoverAuxiliaryType v) _ (fun j => gamM v j _ * affM v j fun r => frm 1 (φK v j r)) (c.car _ (tq v).Y w))
def dp (w : c.K.S.X (CoverAuxiliaryType v)) : DeepCarrierSpace v (lo v 1) := up _ _ _ (dp₀ v w)
def lf {i : ℕ} (y : c.K.X (one c.b) (c.aD 1 i)) : DeepCarrierSpace v (lo v i) := (c.pl v).Φ _ (pw v (2 * k - 1)) _ ((c.pl v).ex _ _ (c.red v y))
def aa (i r : ℕ) := dp v (Vw v r (c.neg i))
def hh (s : Fin 4) (i : ℕ) := lf v (c.hat (c.aD 1 1) s i)
def vb (s : Fin 4) (i r : ℕ) := hh v s i ⊞₂ aa v i r
def DeepCarrierElement (a : MonomialBoxLevel c.b c.V) (d : Fin n → ℕ) (r : ℕ) : DeepCarrierSpace v a := (c.pl v).cn a (nz v d (c.row r) 0)
def Onto (s : Fin 4) : Prop := ∀ i r, ∀ I > i, (c.pl v).off _ i I (vb v s i r) = 0
def OO (i : ℕ) : DeepCarrierSpace v (lo v 1) := prj {g | ∃ r r', g = tb v _ fun _ => swp r r'} (vb v 1 i 0 ⊞₂ DeepCarrierElement v _ (2 * k - Δ.h ·) 0)
end Cx

end JetModuleSystems.S
