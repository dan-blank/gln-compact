import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace PointValuationRing

open Polynomial

variable (k : Type) [Field k] {L : Type} [Field L] [Algebra k L]

local notation "ι" => algebraMap k[X] (RatFunc k)

end PointValuationRing
end Hzk
end G
end PadicSections
