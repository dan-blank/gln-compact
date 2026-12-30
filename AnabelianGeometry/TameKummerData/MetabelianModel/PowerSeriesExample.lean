import AnabelianGeometry.TameKummerData.MetabelianMagnusModel

namespace TameKummerData
open MvPowerSeries

section
variable (p : ℕ) [Fact p.Prime]

local notation "PS" => MvPowerSeries (Fin 2) ℤ_[p]

end

end TameKummerData
