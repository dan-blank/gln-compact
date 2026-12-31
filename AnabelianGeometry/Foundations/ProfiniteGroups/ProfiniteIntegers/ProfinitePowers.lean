import Mathlib

namespace PadicSections
namespace G

def ProfiniteInteger : Type :=
  {a : ∀ n : ℕ+, ZMod n // ∀ (m n : ℕ+) (h : (m : ℕ) ∣ n), ZMod.castHom h (ZMod m) (a n) = a m}

namespace ProfiniteInteger

def ofNat (k : ℕ) : ProfiniteInteger := ⟨fun n => (k : ZMod n), fun m n h => by simp⟩

end ProfiniteInteger

end G
end PadicSections
