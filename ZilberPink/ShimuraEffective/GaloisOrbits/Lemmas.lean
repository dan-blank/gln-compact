import ZilberPink.ShimuraEffective.GaloisOrbits.Statement
import ZilberPink.ShimuraEffective.SizeBounds.Defs
import ZilberPink.Shimura.CanonicalModels.Statements
import ZilberPink.Shimura.GaloisOrbits.Statements
import ZilberPink.UniversalFamilyEffective.ComponentsDegreeBounds

set_option autoImplicit false
noncomputable section
namespace ShimuraEffective.G
open ShimuraZilberPink

def MumfordTateSizeBound : Prop := ∀ (D : LieLatticeDatum) R, Big R → Small D.L R → ∀ U y X, D.Adm U y → D.md U y ≤ D.sd y → GaloisOrbits.Spn U X →
  GaloisOrbits.Spn (D.mt y) ((X + 2) ^ A 9 R)
end ShimuraEffective.G
