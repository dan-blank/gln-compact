module
import all Lean.Environment
public import Lean
public section
open Lean
def partsOf (n : Name) : IO (Array (ModuleData × CompactedRegion)) := readModuleDataPartsOfMod n
