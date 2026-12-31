import AnabelianGeometry.Foundations.ClassFieldTheory.UnramifiedCharacterBound.Statements

namespace PadicSections
namespace G

section Help
variable {p : ℕ} {E A : Type} [Field E] [Field A] [Algebra E A]

theorem geometricSpanWith_le_geometricAutSubgroup (N : Subgroup (GaloisClosureAutGroup E A)) (x : GaloisClosureAutGroup E A) (hx : x ∈ GeometricAutSubgroup p E A) :
    GeometricSpanWith p N x ≤ GeometricAutSubgroup p E A :=
  (Subgroup.closure_le _).2 (Set.insert_subset hx (fun _ hg => (Subgroup.mem_inf.1 hg).2))

end Help

end G
end PadicSections
