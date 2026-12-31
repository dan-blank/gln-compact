import Mathlib
import ZilberPink.ModularCurves.GeneralField.Statements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.C.ComplexFieldTransport

open Polynomial

noncomputable section

def ComplexTypeCopy : Type := ℂ

instance instFieldCC : Field ComplexTypeCopy := inferInstanceAs (Field ℂ)

instance instAlgClosedCC : IsAlgClosed ComplexTypeCopy := inferInstanceAs (IsAlgClosed ℂ)

end

end ZilberPinkModularCurves.C.ComplexFieldTransport
