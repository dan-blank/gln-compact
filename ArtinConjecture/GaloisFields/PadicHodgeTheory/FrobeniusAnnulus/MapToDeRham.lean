import ArtinConjecture.GaloisFields.PadicHodgeTheory.FrobeniusAnnulus.Cocycles
import ArtinConjecture.GaloisFields.PadicHodgeTheory.DeRhamFamilies.TrivialSubspace
import ArtinConjecture.SolubleLayers.PadicPeriods.Statement
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology
open scoped TensorProduct
namespace ArtinGalois.AinfAnnulus
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section Layer
variable (O : Type) [CommRing O] [Algebra (Polynomial ℤ_[p]) O]

def sA (a : Ainf p) : AnnulusBaseChange p O :=
  AdicCompletion.of (Ideal.span {AnnulusTensorVariable p O}) (AnnulusTensor p O) ((1 : O) ⊗ₜ[Polynomial ℤ_[p]] algebraMap (Ainf p) (Q p) a)

def ainfToBdR (a : Ainf p) : BdR p :=
  algebraMap (BdRPlus p) (BdR p) (algebraMap (AinfP p) (BdRPlus p) (algebraMap (Ainf p) (AinfP p) a))

def TensorBdRPlus : Submodule (Qp p) (BdRScalarExtension p) :=
  Submodule.span (Qp p) {x | ∃ (e : Qp p) (b : BdRPlus p), x = e ⊗ₜ[ℤ_[p]] algebraMap (BdRPlus p) (BdR p) b}

structure IsLayer (f n : ℕ) (zr : Roots p) (ιO : O →+* Qp p) : Prop where
  inj : Function.Injective ιO
  X_eq : ιO (PolynomialVariableImage p O) = zr.ζ n - 1
  zp : ∀ a : ℤ_[p], ιO (algebraMap (Polynomial ℤ_[p]) O (Polynomial.C a)) = algebraMap ℤ_[p] (Qp p) a
  complete : IsAdicComplete (Ideal.span {PolynomialVariableImage p O}) O
  ball : ∀ o, ‖ιO o‖ ≤ 1
  roots : ∀ x : Qp p, x ^ (p ^ f - 1) = 1 → ∃ o, ιO o = x

def cyclotomicTwistAtLevel (n : ℕ) (g : Γ p) : O := thetaTr p (PolynomialVariableImage p O) g n

def ρU (n : ℕ) (ιO : O →+* Qp p) {d : ℕ} (ρ : Γ p → Matrix (Fin d) (Fin d) O) (g : Γ p) :
    Module.End (Qp p) (Fin d → Qp p) :=
  Matrix.toLin' ((ιO (cyclotomicTwistAtLevel p O n g)) • (ρ g).map ιO)

end Layer

end
end ArtinGalois.AinfAnnulus

namespace ArtinGalois.PadicHodgeTateDualityStatements
def AnnulusQuotModPIsoCircleAllPrimes : Prop := ∀ (q : ℕ) [Fact q.Prime], ArtinGalois.AinfAnnulus.AnnulusQuotModPIsoCircle q
end ArtinGalois.PadicHodgeTateDualityStatements
