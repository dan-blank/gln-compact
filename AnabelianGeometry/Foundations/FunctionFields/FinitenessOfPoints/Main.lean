import Mathlib

universe u

namespace PadicSections

namespace H

def testPts (L : Type u) [Field L] : Set (L × L) :=
  {q | q.2 ^ 2 = q.1 ^ 8 + 14 * q.1 ^ 4 + 1}

end H

end PadicSections
