import ArtinConjecture.GaloisFields.Statements.ThetaSystems.InfinitesimalCentralCharacter
import ArtinConjecture.GaloisFields.Statements.ThetaSystems.StandardConjugation
set_option autoImplicit false
namespace ArtinGalois.BaseChangeLemmaOfInputs
def FiniteCentralCharacterProperty : Prop := ∀ (k : DworkFamily.St.Fld) [NumberField k] [NumberField.IsCMField k] (c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k) (f : RamanujanSelberg.Form k), ArtinGalois.AutomorphicAnalyticInputs.IsConj c →
  ArtinGalois.Aut.Polarised f → Odd f.n → ∀ z : (RamanujanSelberg.Ad k)ˣ, c z.val = z.val → ∀ g, f.φ (RamanujanSelberg.blockScalarDiagonal f.n z * g) = f.φ g
end ArtinGalois.BaseChangeLemmaOfInputs
