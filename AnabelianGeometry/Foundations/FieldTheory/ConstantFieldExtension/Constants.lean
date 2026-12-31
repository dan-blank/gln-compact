import AnabelianGeometry.Foundations.Curves.KummerPicardTorsion.Statement

namespace PadicSections
namespace G

open HE

variable {K : Type} [Field K]

theorem charP_closure_of_charP_base (p : ℕ) (ka : Type) [Field ka] [CharP ka p] [Algebra ka K] :
    CharP (Cl K) p :=
  charP_of_injective_ringHom ((algebraMap K (Cl K)).comp (algebraMap ka K)).injective p

theorem frobenius_on_closureConstantField_of_kSet {p : ℕ} (hp : p.Prime) [CharP (Cl K) p] (g : GK K) (d : ℕ)
    (h : ∀ x ∈ kSet (K := K) p, g x = x ^ (p ^ d)) :
    ∀ x ∈ ClosureConstantField (K := K) p, g x = x ^ (p ^ d) := by
  have := Fact.mk hp
  intro x hx
  have := RingHom.eqOn_field_closure (f := (g : Cl K →+* Cl K))
    (g := iterateFrobenius (Cl K) p d) (s := kSet (K := K) p)
    (fun y hy => by simpa [iterateFrobenius_def] using h y hy) hx
  simpa [iterateFrobenius_def] using this

end G
end PadicSections
