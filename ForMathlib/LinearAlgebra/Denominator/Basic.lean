import ForMathlib.Compatibility02.Lemmas

variable {ι κ μ : Type*}

namespace Matrix

variable {α : Matrix ι κ ℚ} {β : Matrix κ μ ℚ} {N : ℕ}

variable [Fintype ι] [Fintype κ] [Fintype μ]

theorem den_pos (α : Matrix ι κ ℚ) : 0 < α.den := α.den_ne_zero.bot_lt

end Matrix
